"""Hermetic exact computation script for
arxiv-1701-04472-fixed-points-morphisms (Draft 1).

All checks use exact integer and string arithmetic only (zero floats) and are
strictly diagnostic / illustrative computations outside the pure-kernel Lean 4
formalization (Arxiv1701_04472, 12/12 compared theorems unconditional).
"""

from __future__ import annotations

# First Party
from ouropen_emit import Emitter


def rev(w: str) -> str:
    return w[::-1]


def exch(w: str) -> str:
    return ''.join('1' if ch == '0' else '0' for ch in w[::-1])


def anti(t: str, w: str) -> str:
    return rev(w) if t == 'R' else exch(w)


def closure(w: str, t: str) -> str:
    fn = rev if t == 'R' else exch
    for i in range(len(w)):
        suf = w[i:]
        if suf == fn(suf):
            return w + fn(w[:i])
    return w + fn(w)


def phi_k(k: int) -> dict[str, str]:
    return {'0': '0' + '110' * k, '1': '1' + '001' * k}


def morph_hk(k: int) -> dict[str, str]:
    p = phi_k(k)
    return {'0': p['0'] + p['1'], '1': p['1'] + p['0']}


def apply_m(morph: dict[str, str], w: str) -> str:
    return ''.join(morph[ch] for ch in w)


def main() -> None:
    em = Emitter()
    h_map = morph_hk(2)
    em.check('H0_exact', h_map['0'] == '01101101001001')
    em.check('H1_exact', h_map['1'] == '10010010110110')
    em.check('H_uniform_14', len(h_map['0']) == 14 and len(h_map['1']) == 14)
    em.check(
        'H_epal_and_rmirror',
        exch(h_map['0']) == h_map['0']
        and exch(h_map['1']) == h_map['1']
        and rev(h_map['0']) == h_map['1']
        and rev(h_map['1']) == h_map['0'],
    )

    # 1. Intertwining on all binary words of length <= 8 (511 words)
    words_checked = 0
    for length in range(9):
        for mask in range(1 << length):
            w = ''.join('1' if (mask >> i) & 1 else '0' for i in range(length))
            assert rev(apply_m(h_map, w)) == apply_m(h_map, exch(w))
            assert exch(apply_m(h_map, w)) == apply_m(h_map, rev(w))
            words_checked += 1
    em.check('intertwining_all_len_le_8', words_checked == 511)
    em.emit(
        'intertwining_words',
        words_checked,
        note='Exact intertwining check on all binary words of length <= 8',
    )

    # 2. Closure prefix chain x_0..x_9 under Delta = 0 1^w, Theta = (ERREREER)^w
    theta_period = 'ERREREER'
    xs = ['']
    for n in range(1, 10):
        d = '0' if n == 1 else '1'
        t = theta_period[(n - 1) % 8]
        xs.append(closure(xs[-1] + d, t))
    expected_lens = [0, 2, 4, 7, 14, 28, 56, 98, 196, 392]
    em.check('prefix_lengths_0_to_9', [len(x) for x in xs] == expected_lens)
    em.check(
        'base_prefixes_exact',
        xs[1] == '01'
        and xs[2] == '0110'
        and xs[3] == '0110110'
        and xs[4] == h_map['0'],
    )
    em.check(
        'four_step_recurrence_1_to_5',
        all(xs[n + 4] == apply_m(h_map, xs[n]) for n in range(1, 6)),
    )
    em.check(
        'length_doubling_bound_1_to_8',
        all(len(xs[n + 1]) <= 2 * len(xs[n]) for n in range(1, 9)),
    )
    em.emit('x1_len', len(xs[1]), note='Length of x_1 = 01')
    em.emit('x2_len', len(xs[2]), note='Length of x_2 = 0110')
    em.emit('x3_len', len(xs[3]), note='Length of x_3 = phi_2(0)')
    em.emit('x4_len', len(xs[4]), note='Length of x_4 = H(0)')
    em.emit('x5_len', len(xs[5]), note='Length of x_5 = H(x_1)')
    em.emit('x6_len', len(xs[6]), note='Length of x_6 = H(x_2)')
    em.emit('x7_len', len(xs[7]), note='Length of x_7 = H(x_3)')
    em.emit('x8_len', len(xs[8]), note='Length of x_8 = H^2(0)')
    em.emit('x9_len', len(xs[9]), note='Length of x_9 = H(x_5)')

    # 3. Blondin Masse et al. normalization check (0 1^w, R(ERREREER)^w)
    theta_norm = 'R' + theta_period * 2
    ws = ['']
    for n in range(1, 11):
        d = '0' if n == 1 else '1'
        ws.append(closure(ws[-1] + d, theta_norm[n - 1]))
    em.check(
        'normalization_agrees',
        ws[1] == '0' and all(ws[n + 1] == xs[n] for n in range(1, 10)),
    )

    # 4. Fixed point prefix u[0..195] and explicit exclusions
    u = apply_m(h_map, h_map['0'])
    em.check('u_prefix_len_196', len(u) == 196 and u == xs[8])
    em.check('u_prefix_not_sturmian', u[:3] == '011')
    p1 = apply_m(phi_k(1), u)
    p2 = apply_m(phi_k(2), u)
    idx_phi1 = next(i for i in range(len(u)) if u[i] != p1[i])
    idx_phi2 = next(i for i in range(len(u)) if u[i] != p2[i])
    em.check('mismatch_phi1_at_5', idx_phi1 == 5 and u[5] == '1' and p1[5] == '0')
    em.check('mismatch_phi2_at_35', idx_phi2 == 35 and u[35] == '0' and p2[35] == '1')
    k_max_checked = 24
    idx_phik_ge3 = None
    for k in range(3, k_max_checked + 1):
        pk = apply_m(phi_k(k), u)
        first_diff = next(i for i in range(len(u)) if u[i] != pk[i])
        assert first_diff == 8 and u[8] == '0' and pk[8] == '1'
        idx_phik_ge3 = first_diff
    em.check('mismatch_phik_ge3_at_8', idx_phik_ge3 == 8)
    em.emit('mismatch_idx_phi1', idx_phi1, note='First mismatch index vs phi_1(u)')
    em.emit('mismatch_idx_phi2', idx_phi2, note='First mismatch index vs phi_2(u)')
    em.emit('mismatch_idx_phik', idx_phik_ge3, note='First mismatch index vs phi_k(u), k >= 3')
    em.emit('k_checked_max', k_max_checked, note='input_param: Upper k checked explicitly for phi_k mismatch')

    # 5. Column self-similarity u(14q) = u(q), u(14q + 7) = 1 - u(q)
    em.check(
        'column_identities_q_0_to_13',
        all(
            u[14 * q] == u[q] and u[14 * q + 7] == ('1' if u[q] == '0' else '0')
            for q in range(14)
        ),
    )

    # 6. Exhaustive short_table (52 triples) and offset_table (208 tuples)
    short_pairs = 0
    short_hits = 0
    for t in ('R', 'E'):
        target_a = '1' if t == 'R' else '0'
        for k in range(13):
            for a in ('0', '1'):
                short_pairs += 1
                w = h_map[a][k:] + '1'
                if anti(t, w) == w:
                    assert a == target_a
                    short_hits += 1
    em.check('short_table_52_pairs_4_hits', short_pairs == 52 and short_hits == 4)
    em.emit('short_table_cases', short_pairs, note='Exhaustive (t, k, a) triples in short_table')
    em.emit('short_table_hits', short_hits, note='Palindromic hits in short_table (all with a = t_bar(1))')

    offset_tuples = 0
    offset_hits = []
    for k in range(13):
        for a in ('0', '1'):
            for b in ('0', '1'):
                for c in ('0', '1'):
                    for e in ('0', '1'):
                        offset_tuples += 1
                        if (h_map[a][k:] + h_map[b])[:8] == (e + h_map[c])[:8]:
                            assert k == 6 and a == e
                            offset_hits.append((k, a, b, c, e))
    em.check(
        'offset_table_208_tuples_4_hits',
        offset_tuples == 208 and len(offset_hits) == 4,
    )
    em.emit('offset_table_cases', offset_tuples, note='Exhaustive 8-letter window tuples (k <= 12)')
    em.emit('offset_table_hits', len(offset_hits), note='Matches in offset_table (all at half-shift k = 6)')

    # 7. Companion exploration of H_k = phi_k o mu for k = 1..5 (diagnostic remark)
    fam_rows = []
    family_k_max = 5
    for k in range(1, family_k_max + 1):
        hk = morph_hk(k)
        blen = len(hk['0'])
        half_len = k + 2
        half1 = 'E' + 'R' * k + 'E'
        half2 = 'R' + 'E' * k + 'R'
        theta_k = (half1 + half2) * 3
        xk = ['']
        for n in range(1, 2 * half_len + 2):
            d = '0' if n == 1 else '1'
            xk.append(closure(xk[-1] + d, theta_k[n - 1]))
        ok_shift = xk[half_len] == hk['0'] and all(
            xk[n + half_len] == apply_m(hk, xk[n]) for n in range(1, half_len + 2)
        )
        assert ok_shift
        uk = apply_m(hk, hk['0'])
        puk = apply_m(phi_k(k), uk)
        first_diff = next((i for i in range(len(uk)) if uk[i] != puk[i]), None)
        if k == 1:
            assert first_diff is None
            diff_str = r'none ($\mu^3$)'
            status = r'Fixed by $\varphi_1$'
        else:
            assert first_diff == 15 * k + 5
            diff_str = f'index {first_diff}'
            status = (
                r'Lean-proved ($k=2$)' if k == 2 else r'Finite check only'
            )
        fam_rows.append(
            f'{k} & {blen} & {half_len} & '
            f'$({half1}{half2})^\\omega$ & {diff_str} & {status} \\\\'
        )
    em.check('family_exploration_k1_to_k5', len(fam_rows) == family_k_max)
    em.emit('family_k_max', family_k_max, note='input_param: Upper k in diagnostic H_k = phi_k o mu exploration')
    em.emit_table('family_exploration_rows', '\n'.join(fam_rows))

    # Generated closure-chain table rows for n = 1..8
    chain_rows = []
    labels = [
        r'$01$',
        r'$0110$',
        r'$\varphi_2(0)$',
        r'$H(0)$',
        r'$H(x_1)$',
        r'$H(x_2)$',
        r'$H(x_3)$',
        r'$H^2(0)$',
    ]
    for n in range(1, 9):
        t_ch = theta_period[(n - 1) % 8]
        d_ch = '0' if n == 1 else '1'
        prev_len = len(xs[n - 1])
        cur_len = len(xs[n])
        ratio_str = '---' if n == 1 else f'${cur_len}/{prev_len} \\le 2$'
        chain_rows.append(
            f'{n} & ${d_ch}$ & ${t_ch}$ & {labels[n - 1]} & '
            f'{cur_len} & {ratio_str} \\\\'
        )
    em.emit_table('closure_chain_rows', '\n'.join(chain_rows))

    em.save()


if __name__ == '__main__':
    main()
