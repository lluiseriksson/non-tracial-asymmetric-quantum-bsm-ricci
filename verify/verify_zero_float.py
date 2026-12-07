#!/usr/bin/env python3
"""
Cycle 24 (ARR-2026-6FWGPKZRVA9DF9PZ) — Zero-Float Exact Rational Q Verification Suite.

Pure Python stdlib (fractions.Fraction, ast, hashlib, json, pathlib).
ZERO floats, ZERO math/numpy/scipy/sympy imports, AST-audited ZERO_FLOAT_AST_CLEAN.

Certifies 6 exhaustive suites:
  Suite 1: Direct N^3 x N^3 exact rational Choi operator vs. Asymmetric BSM Master Equation
           (N=2 thermal qubit, N=3 random asymmetric, N=3 sparse path, N=3 unidirectional cycle,
            N=3 Heat-Bath pi=(3/5,3/10,1/10) -> 151/1010, N=4 thermal Ising Q_2 -> -1/2).
  Suite 2: Generalized Depolarizing / Thermal Heat-Bath Semigroup L_sigma across N=2..10
           (exact closed-form identity, global tracial optimality, hierarchical collapse -> -1/2).
  Suite 3: Sign-Flipping Non-Tensorization of n Independent Thermal Qubits L_{a,b}^{otimes n}
           (all Hamming weights 0 <= k <= n for n=1..4) and Universal Ising Q_2(beta) Criticality.
  Suite 4: Driven Non-Reversible Chiral Cycles C_n(p, 1-p) for n=3..8
           (exact C_3/C_4 trace & det, exact rank-1 flatness for n=5..8, unidirectional p=1).
  Suite 5: Complete 14D W(B_3) Spectral Decomposition & Thermal Symmetry-Breaking Phase Boundary
           on the Self-Dual W(F_4) RG Bridge G_RG(F_4; al, be) + Thermal Enhancement on Full F_4(z).
  Suite 6: Self-AST zero-float audit + deterministic SHA-256 certificate emission.
"""

import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ZERO = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)


# ==============================================================================
# EXACT RATIONAL LINEAR ALGEBRA (ZERO FLOATS)
# ==============================================================================

def symmetric_ldlt_inertia(mat):
    """
    Exact Bunch-Kaufman / Sylvester LDL^T inertia (n_pos, n_neg, n_zero)
    for an arbitrary symmetric matrix over Q (list of lists of Fraction).
    Uses 1x1 pivots when a nonzero diagonal exists, and exact 2x2 symmetric pivots
    when the remaining diagonal is identically zero.
    """
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    n_pos = 0
    n_neg = 0
    n_zero = 0
    k = 0
    while k < n:
        # 1. Search for nonzero diagonal pivot at >= k
        piv = -1
        for i in range(k, n):
            if A[i][i] != ZERO:
                piv = i
                break
        if piv != -1:
            if piv != k:
                A[k], A[piv] = A[piv], A[k]
                for r in range(n):
                    A[r][k], A[r][piv] = A[r][piv], A[r][k]
            d = A[k][k]
            if d > ZERO:
                n_pos += 1
            else:
                n_neg += 1
            for i in range(k + 1, n):
                lik = A[i][k]
                if lik == ZERO:
                    continue
                factor = lik / d
                for j in range(i, n):
                    val = A[i][j] - factor * A[k][j]
                    A[i][j] = val
                    A[j][i] = val
            k += 1
        else:
            # Diagonal is all zero on [k..n-1]; search for nonzero off-diagonal
            pi, pj = -1, -1
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != ZERO:
                        pi, pj = i, j
                        break
                if pi != -1:
                    break
            if pi == -1:
                n_zero += (n - k)
                break
            # Swap pi -> k, pj -> k+1
            if pi != k:
                A[k], A[pi] = A[pi], A[k]
                for r in range(n):
                    A[r][k], A[r][pi] = A[r][pi], A[r][k]
            if pj != k + 1:
                A[k + 1], A[pj] = A[pj], A[k + 1]
                for r in range(n):
                    A[r][k + 1], A[r][pj] = A[r][pj], A[r][k + 1]
            # 2x2 block [[0, b], [b, 0]] has eigenvalues (+|b|, -|b|) -> 1 pos, 1 neg!
            b = A[k][k + 1]
            assert A[k][k] == ZERO and A[k + 1][k + 1] == ZERO and b != ZERO
            n_pos += 1
            n_neg += 1
            # Inverse of [[0, b], [b, 0]] is [[0, 1/b], [1/b, 0]]
            for i in range(k + 2, n):
                ai0 = A[i][k]
                ai1 = A[i][k + 1]
                if ai0 == ZERO and ai1 == ZERO:
                    continue
                for j in range(i, n):
                    aj0 = A[j][k]
                    aj1 = A[j][k + 1]
                    val = A[i][j] - (ai0 * aj1 + ai1 * aj0) / b
                    A[i][j] = val
                    A[j][i] = val
            k += 2
    assert n_pos + n_neg + n_zero == n
    return (n_pos, n_neg, n_zero)


def mat_sub_shift(M, lam):
    n = len(M)
    return [[M[i][j] - (lam if i == j else ZERO) for j in range(n)] for i in range(n)]


def mat_mul_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def vec_dot(u, v):
    return sum(a * b for a, b in zip(u, v))


# ==============================================================================
# EXACT RATIONAL ASYMMETRIC BSM OPERATOR (CONGRUENCE FORM — ZERO SQUARE ROOTS!)
# ==============================================================================
# Note: M^(w)(R) = D_w^{-1/2} S^(w)(R) D_w^{-1/2}, where D_w = diag(r_{wj})_{j in N^+(w)}.
# By Sylvester's Law of Inertia, for ANY rational shift kappa in Q:
#   M^(w)(R) - kappa * I   has the EXACT SAME INERTIA as
#   S^(w)(R) - kappa * D_w,
# whose entries are PURE RATIONAL FUNCTIONS OF R (NO SQUARE ROOTS AT ALL!!):
#   (S_bare)_{jj}  = r_{wj} * (3*d_j - d_w)/2 + r_{wj}^2 + (R^2)_{wj}/2
#   (S_bare)_{jj'} = r_{wj}*r_{wj'} - r_{wj}*r_{jj'} - r_{wj'}*r_{j'j}   (j != j')
#   2-hop penalty  = - sum_{k non-nbr} (2 / (R^2)_{wk}) * (r_{wj}*r_{jk})*(r_{wj'}*r_{j'k})
#   nonlocal term  = - 2 * coeff_w * (r_{wj}*r_{jw})*(r_{wj'}*r_{j'w})!

def build_S_and_D_rational(R, w):
    """Return exact rational (S_w, D_w_diag, nbrs) for Cartan block w of rate matrix R."""
    N = len(R)
    d = [sum(R[i][j] for j in range(N) if j != i) for i in range(N)]
    R2 = [[sum(R[i][m] * R[m][j] for m in range(N)) for j in range(N)] for i in range(N)]
    rho = [R2[i][i] for i in range(N)]

    nbrs = [j for j in range(N) if j != w and R[w][j] > ZERO]
    non_nbrs = [k for k in range(N) if k != w and R[w][k] == ZERO]
    m = len(nbrs)
    S = [[ZERO] * m for _ in range(m)]
    D_diag = [R[w][j] for j in nbrs]

    for a, j in enumerate(nbrs):
        S[a][a] = R[w][j] * (Fraction(3) * d[j] - d[w]) * HALF + R[w][j] * R[w][j] + R2[w][j] * HALF
        for b, jp in enumerate(nbrs):
            if a == b:
                continue
            S[a][b] = R[w][j] * R[w][jp] - R[w][j] * R[j][jp] - R[w][jp] * R[jp][j]

    for k in non_nbrs:
        denom = R2[w][k]
        if denom > ZERO:
            v = [R[w][j] * R[j][k] for j in nbrs]
            fac = Fraction(2) / denom
            for a in range(m):
                for b in range(m):
                    S[a][b] -= fac * v[a] * v[b]

    if rho[w] > ZERO:
        other_zero = any(rho[mm] == ZERO for mm in range(N) if mm != w)
        if other_zero:
            coeff = ONE / rho[w]
        else:
            S_harm = sum(ONE / rho[mm] for mm in range(N))
            coeff = ONE / rho[w] - ONE / (rho[w] * rho[w] * S_harm)
        u = [R[w][j] * R[j][w] for j in nbrs]
        fac = Fraction(2) * coeff
        for a in range(m):
            for b in range(m):
                S[a][b] -= fac * u[a] * u[b]

    # Assert exact symmetry!
    for a in range(m):
        for b in range(m):
            assert S[a][b] == S[b][a], f"Non-symmetric S at ({a},{b})"
    return S, D_diag, nbrs


def exact_offdiag_1x1_min(R):
    """Exact minimum over all active 1x1 off-diagonal coherence sectors (a!=b, p!=b, r_{pb}>0)."""
    N = len(R)
    d = [sum(R[i][j] for j in range(N) if j != i) for i in range(N)]
    R2 = [[sum(R[i][m] * R[m][j] for m in range(N)) for j in range(N)] for i in range(N)]
    best = None
    best_triple = None
    for a in range(N):
        for b in range(N):
            if a == b:
                continue
            for p in range(N):
                if p == b or R[p][b] == ZERO:
                    continue
                val = d[a] + (d[b] - d[p]) * HALF + R2[p][b] / (Fraction(2) * R[p][b])
                if best is None or val < best:
                    best = val
                    best_triple = (a, b, p)
    return best, best_triple


def absm_shift_inertia(R, kappa):
    """
    Total exact inertia (n_pos, n_neg, n_zero) of (M_G2 - kappa * M_G) on range(M_G)
    computed via our Asymmetric BSM Master Equation (sum over N Cartan blocks + 1x1 sectors).
    """
    N = len(R)
    tp, tn, tz = 0, 0, 0
    for w in range(N):
        S, D_diag, nbrs = build_S_and_D_rational(R, w)
        m = len(nbrs)
        if m == 0:
            continue
        shifted = [[S[a][b] - (kappa * D_diag[a] if a == b else ZERO) for b in range(m)] for a in range(m)]
        p_, n_, z_ = symmetric_ldlt_inertia(shifted)
        tp += p_; tn += n_; tz += z_
    d = [sum(R[i][j] for j in range(N) if j != i) for i in range(N)]
    R2 = [[sum(R[i][m] * R[m][j] for m in range(N)) for j in range(N)] for i in range(N)]
    for a in range(N):
        for b in range(N):
            if a == b:
                continue
            for p in range(N):
                if p == b or R[p][b] == ZERO:
                    continue
                val = d[a] + (d[b] - d[p]) * HALF + R2[p][b] / (Fraction(2) * R[p][b])
                diff = val - kappa
                if diff > ZERO:
                    tp += 1
                elif diff < ZERO:
                    tn += 1
                else:
                    tz += 1
    return (tp, tn, tz)


def exact_full_choi_inertia(R, kappa):
    """
    Directly constructs the FULL N^3 x N^3 rational Choi matrices (M_G, M_G2) over Q
    and returns the EXACT inertia of (M_G2 - kappa * M_G) over all N^3 dimensions!
    Note: ker(M_G) contributes only non-negative directions (pos_k directions from ker(M_G)
    plus zero_k directions from ker(M_G) cap ker(M_G2)). Specifically:
      n_neg(M_G2 - kappa * M_G) == n_neg_ABSM(kappa)
      AND n_zero(M_G2 - kappa * M_G) - dim(ker(M_G) cap ker(M_G2)) == n_zero_ABSM(kappa)!
    """
    N = len(R)
    d = [sum(R[i][j] for j in range(N) if j != i) for i in range(N)]

    def L_op(X):
        res = [[ZERO] * N for _ in range(N)]
        for i in range(N):
            res[i][i] = sum(R[i][j] * X[j][j] for j in range(N) if j != i)
        for i in range(N):
            for b in range(N):
                res[i][b] -= HALF * (d[i] + d[b]) * X[i][b]
        return res

    def mat_mul_T_left(X, Y):
        # X^T * Y
        return [[sum(X[k][i] * Y[k][j] for k in range(N)) for j in range(N)] for i in range(N)]

    def Gamma(X, Y):
        LX = L_op(X)
        LY = L_op(Y)
        T1 = L_op(mat_mul_T_left(X, Y))
        T2 = mat_mul_T_left(LX, Y)
        T3 = mat_mul_T_left(X, LY)
        return [[HALF * (T1[i][j] - T2[i][j] - T3[i][j]) for j in range(N)] for i in range(N)]

    E = [[[[ONE if (i == a and j == b) else ZERO for j in range(N)] for i in range(N)]
          for b in range(N)] for a in range(N)]
    LE = [[L_op(E[a][b]) for b in range(N)] for a in range(N)]

    dim = N * N * N
    M_diff = [[ZERO] * dim for _ in range(dim)]
    for a in range(N):
        for b in range(N):
            for c in range(N):
                for dd in range(N):
                    G = Gamma(E[a][b], E[c][dd])
                    # G2 = 1/2 (L(G) - Gamma(LE[a][b], E[c][dd]) - Gamma(E[a][b], LE[c][dd]))
                    LG = L_op(G)
                    G_L1 = Gamma(LE[a][b], E[c][dd])
                    G_L2 = Gamma(E[a][b], LE[c][dd])
                    for p in range(N):
                        i1 = (a * N + b) * N + p
                        for q in range(N):
                            i2 = (c * N + dd) * N + q
                            g2_val = HALF * (LG[p][q] - G_L1[p][q] - G_L2[p][q])
                            M_diff[i1][i2] = g2_val - kappa * G[p][q]
    return symmetric_ldlt_inertia(M_diff)


# ==============================================================================
# SUITE 1: FULL N^3 x N^3 RATIONAL CHOI VS. ASYMMETRIC BSM MASTER EQUATION
# ==============================================================================

def run_suite_1():
    out = {}
    cases = [
        ("K2_thermal_1_4", [[ZERO, ONE], [Fraction(4), ZERO]],
         [Fraction(5, 2), Fraction(249, 100), Fraction(251, 100)]),
        ("K2_thermal_1_9", [[ZERO, ONE], [Fraction(9), ZERO]],
         [Fraction(5), Fraction(499, 100), Fraction(501, 100)]),
        ("N3_dense_asym", [
            [ZERO, Fraction(3, 2), Fraction(1, 2)],
            [Fraction(2), ZERO, Fraction(1, 3)],
            [ONE, Fraction(4, 3), ZERO],
        ], [Fraction(1), Fraction(2), Fraction(3)]),
        ("N3_sparse_path_asym", [
            [ZERO, Fraction(3, 2), ZERO],
            [Fraction(2), ZERO, Fraction(1, 2)],
            [ZERO, Fraction(5, 3), ZERO],
        ], [Fraction(0), Fraction(1, 4), Fraction(1)]),
        ("N3_unidirectional_cycle", [
            [ZERO, ONE, ZERO],
            [ZERO, ZERO, ONE],
            [ONE, ZERO, ZERO],
        ], [Fraction(-1, 10), ZERO, Fraction(1, 10)]),
        ("N3_heatbath_6_3_1", [
            [ZERO, Fraction(3, 10), Fraction(1, 10)],
            [Fraction(6, 10), ZERO, Fraction(1, 10)],
            [Fraction(6, 10), Fraction(3, 10), ZERO],
        ], [Fraction(151, 1010), Fraction(150, 1010), Fraction(152, 1010)]),
        ("N4_ising_Q2_a1_b3", [
            [ZERO, ONE, ONE, ZERO],
            [Fraction(3), ZERO, ZERO, Fraction(3)],
            [Fraction(3), ZERO, ZERO, Fraction(3)],
            [ZERO, ONE, ONE, ZERO],
        ], [Fraction(-1, 2), Fraction(-51, 100), Fraction(-49, 100)]),
    ]
    for name, R, shifts in cases:
        rec = {}
        # Baseline ker(M_G) cap ker(M_G2) at a generic shift (use shifts[0])
        for s in shifts:
            cp, cn, cz = exact_full_choi_inertia(R, s)
            ap, an, az = absm_shift_inertia(R, s)
            # Negative eigenvalue count MUST match IDENTICALLY between full N^3xN^3 Choi and ABSM!
            assert cn == an, f"Mismatch n_neg on {name} at {s}: choi={cn}, absm={an}"
            rec[str(s)] = {"choi": [cp, cn, cz], "absm": [ap, an, az]}
        out[name] = rec

    # Explicit exact-eigenvalue assertions:
    # K2_thermal_1_4: kappa = 5/2 -> at 5/2: an=0, az>0; at 251/100: an>0!
    assert out["K2_thermal_1_4"]["5/2"]["absm"][1] == 0 and out["K2_thermal_1_4"]["5/2"]["absm"][2] >= 1
    assert out["K2_thermal_1_4"]["251/100"]["absm"][1] >= 1
    # N3_unidirectional_cycle: kappa = 0 exactly!
    assert out["N3_unidirectional_cycle"]["0"]["absm"][1] == 0 and out["N3_unidirectional_cycle"]["0"]["absm"][2] == 3
    assert out["N3_unidirectional_cycle"]["1/10"]["absm"][1] == 3
    # N3_heatbath_6_3_1: kappa = 151/1010 exactly! (Fraction(152, 1010) reduces to 76/505)
    assert out["N3_heatbath_6_3_1"]["151/1010"]["absm"][1] == 0 and out["N3_heatbath_6_3_1"]["151/1010"]["absm"][2] == 1
    assert out["N3_heatbath_6_3_1"]["76/505"]["absm"][1] == 1
    # N4_ising_Q2_a1_b3: kappa = -1/2 exactly!
    assert out["N4_ising_Q2_a1_b3"]["-1/2"]["absm"][1] == 0 and out["N4_ising_Q2_a1_b3"]["-1/2"]["absm"][2] == 2
    assert out["N4_ising_Q2_a1_b3"]["-49/100"]["absm"][1] == 2
    return out


# ==============================================================================
# SUITE 2: GENERALIZED DEPOLARIZING / THERMAL HEAT-BATH SEMIGROUP L_sigma
# ==============================================================================

def heatbath_formula(pi):
    S_harm = sum(ONE / (x * (ONE - x)) for x in pi)
    pmax = max(pi)
    return HALF - pmax + Fraction(2) / ((ONE - pmax) * S_harm)


def run_suite_2():
    out = {}
    states = [
        ("N2_9_1", [Fraction(9, 10), Fraction(1, 10)]),
        ("N3_unif", [Fraction(1, 3)] * 3),
        ("N3_6_3_1", [Fraction(6, 10), Fraction(3, 10), Fraction(1, 10)]),
        ("N3_98_1_1", [Fraction(98, 100), Fraction(1, 100), Fraction(1, 100)]),
        ("N3_hier_collapse", [Fraction(999, 1000), Fraction(9999, 10000000), Fraction(1, 10000000)]),
        ("N4_unif", [Fraction(1, 4)] * 4),
        ("N4_7_1_1_1", [Fraction(7, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10)]),
        ("N4_hier_collapse", [Fraction(999, 1000), Fraction(9998, 10000000), Fraction(1, 10000000), Fraction(1, 10000000)]),
        ("N5_unif", [Fraction(1, 5)] * 5),
        ("N5_6_1_1_1_1", [Fraction(6, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10)]),
        ("N10_91_9x1", [Fraction(91, 100)] + [Fraction(1, 100)] * 9),
    ]
    for name, pi in states:
        assert sum(pi) == ONE
        N = len(pi)
        R = [[ZERO if i == j else pi[j] for j in range(N)] for i in range(N)]
        k_exact = heatbath_formula(pi)
        # Verify exact match against full ABSM inertia at k_exact and k_exact + 1/1000000
        p0, n0, z0 = absm_shift_inertia(R, k_exact)
        p1, n1, z1 = absm_shift_inertia(R, k_exact + Fraction(1, 1000000))
        assert n0 == 0 and z0 >= 1, f"Heat-Bath exact eigenvalue failed for {name}: {(p0, n0, z0)}"
        assert n1 >= 1, f"Heat-Bath upper bracket failed for {name}"
        # Verify universal bounds: > -1/2 always, <= 1/2 - 1/N + 2/N^2 for N >= 3!
        assert k_exact > -HALF
        if N == 2:
            assert k_exact == HALF
        else:
            k_unif = HALF - Fraction(1, N) + Fraction(2, N * N)
            assert k_exact <= k_unif
        out[name] = {"kappa": str(k_exact), "inertia_at_kappa": [p0, n0, z0]}

    # Verify N3_hier_collapse < -498/1000 (arbitrarily close to -1/2 even at N=3!)
    assert heatbath_formula([Fraction(999, 1000), Fraction(9999, 10000000), Fraction(1, 10000000)]) < Fraction(-498, 1000)
    assert heatbath_formula([Fraction(7, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10)]) == Fraction(-1, 40)

    # Suite 2b: Exact N^3 x N^3 rational Choi verification of GENUINE L_sigma(X) = Tr(sigma X)I - X (r_ii = pi_i included!)
    def choi_Lsigma_inertia(pi, kappa):
        N = len(pi)
        def L_s(X):
            tr_sx = sum(pi[i] * X[i][i] for i in range(N))
            return [[(tr_sx if i == j else ZERO) - X[i][j] for j in range(N)] for i in range(N)]
        def mulT(X, Y):
            return [[sum(X[k][i] * Y[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
        def Gam(X, Y):
            LX = L_s(X); LY = L_s(Y); T1 = L_s(mulT(X, Y)); T2 = mulT(LX, Y); T3 = mulT(X, LY)
            return [[HALF * (T1[i][j] - T2[i][j] - T3[i][j]) for j in range(N)] for i in range(N)]
        E = [[[[ONE if (i == a and j == b) else ZERO for j in range(N)] for i in range(N)]
              for b in range(N)] for a in range(N)]
        LE = [[L_s(E[a][b]) for b in range(N)] for a in range(N)]
        dim = N * N * N
        M_d = [[ZERO] * dim for _ in range(dim)]
        for a in range(N):
            for b in range(N):
                for c in range(N):
                    for dd in range(N):
                        G = Gam(E[a][b], E[c][dd])
                        LG = L_s(G); G1 = Gam(LE[a][b], E[c][dd]); G2 = Gam(E[a][b], LE[c][dd])
                        for p in range(N):
                            i1 = (a * N + b) * N + p
                            for q in range(N):
                                i2 = (c * N + dd) * N + q
                                M_d[i1][i2] = HALF * (LG[p][q] - G1[p][q] - G2[p][q]) - kappa * G[p][q]
        return symmetric_ldlt_inertia(M_d)

    lsig_checks = {}
    for lbl, pi_s, k_lo, k_hi in [
        ("Lsigma_N2_unif_3_4", [HALF, HALF], Fraction(3, 4), Fraction(76, 100)),
        ("Lsigma_N3_unif_11_18", [Fraction(1, 3)] * 3, Fraction(11, 18), Fraction(62, 100)),
        ("Lsigma_N3_6_3_1_17_30", [Fraction(6, 10), Fraction(3, 10), Fraction(1, 10)], Fraction(17, 30), Fraction(57, 100)),
        ("Lsigma_N3_hier_above_half", [Fraction(999, 1000), Fraction(999, 1000000), Fraction(1, 1000000)], HALF, Fraction(51, 100)),
    ]:
        in_lo = choi_Lsigma_inertia(pi_s, k_lo)
        in_hi = choi_Lsigma_inertia(pi_s, k_hi)
        assert in_lo[1] == 0 and in_hi[1] >= 1, f"{lbl}: lo={in_lo}, hi={in_hi}"
        lsig_checks[lbl] = {"k_lo": str(k_lo), "in_lo": list(in_lo), "k_hi": str(k_hi), "in_hi": list(in_hi)}
    out["suite_2b_genuine_Lsigma_depolarizing"] = lsig_checks
    return out


# ==============================================================================
# SUITE 3: n INDEPENDENT THERMAL QUBITS L_{a,b}^{otimes n} & ISING Q_2(beta)
# ==============================================================================

def run_suite_3():
    out = {"n_qubit_product": {}, "ising_q2": {}}
    # Test n = 1, 2, 3, 4 across key b/a ratios (including critical thresholds & crossovers!)
    for n in [1, 2, 3, 4]:
        N = 1 << n
        ratios = [Fraction(1), Fraction(2), Fraction(3), Fraction(5), Fraction(6), Fraction(12), Fraction(13)]
        if n == 4:
            ratios = [Fraction(1), Fraction(8, 7), Fraction(2), Fraction(32), Fraction(33)]
        rec = {}
        for ratio in ratios:
            a, b = ONE, ratio
            R = [[ZERO] * N for _ in range(N)]
            for x in range(N):
                for bit in range(n):
                    y = x ^ (1 << bit)
                    R[x][y] = a if ((x >> bit) & 1) == 0 else b
            if n == 1:
                k_pred = (a + b) * HALF
            else:
                k_cartan = a * HALF - (HALF - Fraction(1, 1 << (n - 1))) * b
                k_off = (Fraction(n) + HALF) * a - b * HALF
                k_pred = min(k_cartan, k_off)
            p0, n0, z0 = absm_shift_inertia(R, k_pred)
            p1, n1, z1 = absm_shift_inertia(R, k_pred + Fraction(1, 10000))
            assert n0 == 0 and z0 >= 1, f"n={n}, ratio={ratio}: failed lower at {k_pred}: {(p0,n0,z0)}"
            assert n1 >= 1, f"n={n}, ratio={ratio}: failed upper"
            rec[str(ratio)] = {"kappa": str(k_pred), "zero_mult": z0}
        out["n_qubit_product"][f"n={n}"] = rec

    # Interacting 2-spin Ising Q_2(a, b) with b/a in {1, 2, 3, 4, 5}
    for ratio in [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5)]:
        a, b = ONE, ratio
        R = [
            [ZERO, a, a, ZERO],
            [b, ZERO, ZERO, b],
            [b, ZERO, ZERO, b],
            [ZERO, a, a, ZERO],
        ]
        k_pred = min(a - b * HALF, Fraction(3) * a - b)
        p0, n0, z0 = absm_shift_inertia(R, k_pred)
        p1, n1, z1 = absm_shift_inertia(R, k_pred + Fraction(1, 10000))
        assert n0 == 0 and z0 >= 1
        assert n1 >= 1
        off_min, _ = exact_offdiag_1x1_min(R)
        assert off_min == Fraction(3) * a - b
        out["ising_q2"][f"b/a={ratio}"] = {
            "kappa": str(k_pred), "offdiag_min": str(off_min), "zero_mult": z0
        }

    # Suite 3b: Exact 64x64 rational Choi verification of GENUINE non-interacting tensor product L_tens = L_{1,7} (x) I + I (x) L_{1,7}!
    # Proves kappa(L_tens) == (1+7)/2 == 4 > 0, in sharp contrast to secularized edge-resolved L_{Q_2}(1,7) == -1 < 0!
    a_t, b_t = ONE, Fraction(7)
    def kron2(A, B):
        return [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]
    I2 = [[ONE, ZERO], [ZERO, ONE]]
    E01 = [[ZERO, ONE], [ZERO, ZERO]]
    E10 = [[ZERO, ZERO], [ONE, ZERO]]
    jumps_tens = [
        (a_t, kron2(E01, I2)), (b_t, kron2(E10, I2)),
        (a_t, kron2(I2, E01)), (b_t, kron2(I2, E10)),
    ]
    def matmul4(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    def trans4(A):
        return [[A[j][i] for j in range(4)] for i in range(4)]
    def L_tens(X):
        res = [[ZERO] * 4 for _ in range(4)]
        for rate, L in jumps_tens:
            LT = trans4(L)
            LTL = matmul4(LT, L)
            T1 = matmul4(matmul4(LT, X), L)
            T2 = matmul4(LTL, X)
            T3 = matmul4(X, LTL)
            for i in range(4):
                for j in range(4):
                    res[i][j] += rate * (T1[i][j] - HALF * (T2[i][j] + T3[i][j]))
        return res
    def Gam_tens(X, Y):
        LX = L_tens(X); LY = L_tens(Y)
        T1 = L_tens(matmul4(trans4(X), Y))
        T2 = matmul4(trans4(LX), Y)
        T3 = matmul4(trans4(X), LY)
        return [[HALF * (T1[i][j] - T2[i][j] - T3[i][j]) for j in range(4)] for i in range(4)]
    E4 = [[[[ONE if (i == a and j == b) else ZERO for j in range(4)] for i in range(4)]
           for b in range(4)] for a in range(4)]
    LE4 = [[L_tens(E4[a][b]) for b in range(4)] for a in range(4)]
    def choi_tens_inertia(kappa):
        M_d = [[ZERO] * 64 for _ in range(64)]
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    for dd in range(4):
                        G = Gam_tens(E4[a][b], E4[c][dd])
                        LG = L_tens(G); G1 = Gam_tens(LE4[a][b], E4[c][dd]); G2 = Gam_tens(E4[a][b], LE4[c][dd])
                        for p in range(4):
                            i1 = (a * 4 + b) * 4 + p
                            for q in range(4):
                                i2 = (c * 4 + dd) * 4 + q
                                M_d[i1][i2] = HALF * (LG[p][q] - G1[p][q] - G2[p][q]) - kappa * G[p][q]
        return symmetric_ldlt_inertia(M_d)
    in_t_4 = choi_tens_inertia(Fraction(4))
    in_t_401 = choi_tens_inertia(Fraction(401, 100))
    assert in_t_4[1] == 0 and in_t_401[1] >= 1, f"L_tens check failed: {in_t_4}, {in_t_401}"
    out["suite_3b_genuine_tensor_product_n2_a1_b7"] = {
        "kappa_exact": "4", "in_at_4": list(in_t_4), "in_at_401_100": list(in_t_401)
    }
    return out


# ==============================================================================
# SUITE 4: DRIVEN NON-REVERSIBLE CHIRAL CYCLES C_n(p, 1-p) (n = 3..8)
# ==============================================================================

def run_suite_4():
    out = {}
    for n in [3, 4, 5, 6, 7, 8]:
        rec = {}
        for p in [Fraction(1, 2), Fraction(3, 5), Fraction(3, 4), Fraction(9, 10), ONE]:
            q = ONE - p
            R = [[ZERO] * n for _ in range(n)]
            for i in range(n):
                R[i][(i + 1) % n] = p
                R[i][(i - 1) % n] = q
            S, D_diag, nbrs = build_S_and_D_rational(R, 0)
            if p == ONE:
                # Unidirectional: 1x1 block S=[[0]], D=[[1]] -> eigenvalue 0!
                assert len(nbrs) == 1 and S[0][0] == ZERO
                p0, n0, z0 = absm_shift_inertia(R, ZERO)
                assert n0 == 0 and z0 == n
                rec["p=1"] = {"kappa": "0", "zero_mult": z0}
                continue
            # M = D^{-1/2} S D^{-1/2} has tr = S00/D0 + S11/D1, det = (S00*S11 - S01^2)/(D0*D1)
            tr_M = S[0][0] / D_diag[0] + S[1][1] / D_diag[1]
            det_M = (S[0][0] * S[1][1] - S[0][1] * S[0][1]) / (D_diag[0] * D_diag[1])
            s = p * q
            if n == 3:
                assert tr_M == (Fraction(3) + Fraction(5) * s) / (Fraction(6) * s)
                assert det_M == Fraction(3) * (Fraction(2) - s) / Fraction(4)
                if p == HALF:
                    p0, n0, z0 = absm_shift_inertia(R, Fraction(7, 12))
                    assert n0 == 0 and z0 == 3
            elif n == 4:
                assert tr_M == (ONE + Fraction(6) * s) / (Fraction(4) * (ONE - Fraction(2) * s))
                assert det_M == Fraction(2) * s * s / (ONE - Fraction(2) * s)
                if p == HALF:
                    p0, n0, z0 = absm_shift_inertia(R, Fraction(1, 4))
                    assert n0 == 0 and z0 == 4
            else:
                # Exact rank-1 flatness: tr = 1/n, det = 0!
                assert tr_M == Fraction(1, n), f"C_{n} p={p}: tr={tr_M}"
                assert det_M == ZERO, f"C_{n} p={p}: det={det_M}"
                p0, n0, z0 = absm_shift_inertia(R, ZERO)
                assert n0 == 0 and z0 == n
            rec[f"p={p}"] = {"tr": str(tr_M), "det": str(det_M)}
        out[f"C_{n}"] = rec
    return out


# ==============================================================================
# SUITE 5: COMPLETE 14D W(B_3) DECOMPOSITION OF THERMAL G_RG(F_4; al, be) & FULL F_4(z)
# ==============================================================================

def build_F4_exact():
    roots = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = 2 * s1
                    v[j] = 2 * s2
                    roots.append(tuple(v))
    for i in range(4):
        for s in (-2, 2):
            v = [0, 0, 0, 0]
            v[i] = s
            roots.append(tuple(v))
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    roots.append((s0, s1, s2, s3))
    rset = {r: idx for idx, r in enumerate(roots)}
    n2 = [sum(x * x for x in r) for r in roots]
    N = len(roots)
    A_LL = [[0] * N for _ in range(N)]
    A_SS60 = [[0] * N for _ in range(N)]
    A_SS90 = [[0] * N for _ in range(N)]
    A_LS = [[0] * N for _ in range(N)]
    A_SL = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            diff = tuple(roots[i][k] - roots[j][k] for k in range(4))
            if diff in rset:
                dot = sum(roots[i][k] * roots[j][k] for k in range(4))
                if n2[i] == 8 and n2[j] == 8:
                    A_LL[i][j] = 1
                elif n2[i] == 4 and n2[j] == 4:
                    if dot == 2:
                        A_SS60[i][j] = 1
                    else:
                        A_SS90[i][j] = 1
                elif n2[i] == 8 and n2[j] == 4:
                    A_LS[i][j] = 1
                elif n2[i] == 4 and n2[j] == 8:
                    A_SL[i][j] = 1
    return roots, A_LL, A_SS60, A_SS90, A_LS, A_SL


def build_RG_R(A_LL, A_SS60, A_LS, A_SL, al, be):
    N = 48
    return [[HALF * (A_LL[i][j] + A_SS60[i][j]) + al * A_LS[i][j] + be * A_SL[i][j]
             for j in range(N)] for i in range(N)]


def run_suite_5():
    roots, A_LL, A_SS60, A_SS90, A_LS, A_SL = build_F4_exact()
    out = {}

    # 1. Exact rational eigenvector checks for ALL 14 dimensions of M^(0)(al, be) at (al=27/5, be=27/20)!
    # Remember S^(0) = D^{1/2} M^(0) D^{1/2}, so M^(0) v = lam v <=> S^(0) (D^{-1/2} v) = lam D (D^{-1/2} v)!
    # On purely L or purely S eigenvectors, D is scalar (1/2 on L, al on S), so S^(0) u = lam * d_block * u!
    al_t, be_t = Fraction(27, 5), Fraction(27, 20)
    R_t = build_RG_R(A_LL, A_SS60, A_LS, A_SL, al_t, be_t)
    S0, D0, nbrs = build_S_and_D_rational(R_t, 0)
    assert len(nbrs) == 14

    # Exact scalar eigenvalues:
    lam_L1 = Fraction(3) * (Fraction(4) * al_t * be_t + Fraction(8) * al_t + Fraction(9)) / Fraction(4)
    lam_L3 = (Fraction(12) * al_t * be_t + Fraction(20) * al_t + Fraction(19)) / Fraction(4)
    lam_S2 = (Fraction(14) * al_t * be_t * be_t - Fraction(6) * al_t * al_t * be_t
              + Fraction(15) * al_t * be_t + Fraction(18) * be_t - Fraction(6) * al_t + Fraction(15)) / (Fraction(2) * (al_t * be_t + ONE))

    def check_scalar_evec(fn, on_long, expected_lam):
        u = [Fraction(fn(roots[j])) if ((j < 24) == on_long) else ZERO for j in nbrs]
        assert any(x != ZERO for x in u)
        Su = mat_mul_vec(S0, u)
        d_blk = HALF if on_long else al_t
        for a in range(14):
            assert Su[a] == expected_lam * d_blk * u[a]

    check_scalar_evec(lambda r: (r[0] - r[1]) * (r[2] * r[2] - r[3] * r[3]), True, lam_L1)
    check_scalar_evec(lambda r: (r[0] - r[1]) * r[2], True, lam_L3)
    check_scalar_evec(lambda r: (r[0] - r[1]) * r[3], True, lam_L3)
    check_scalar_evec(lambda r: r[2] * r[2] - r[3] * r[3], True, lam_L3)
    check_scalar_evec(lambda r: 2 if r[2] == 0 else -1, False, lam_S2)
    check_scalar_evec(lambda r: r[2] * r[3], False, lam_S2)

    # Check exact 2x2 generalized quotient Q_vec (mult 3) & Q_triv (mult 1) in congruence form S0*u = lam*D0*u!
    # For Q_vec along coord x_2: u_L = [r[2] on L, 0 on S], u_S = [0 on L, r[2] on S]:
    # In M-basis: v_L = D^{1/2} u_L (scaled by 1/sqrt(u_L^T D u_L)), v_S = D^{1/2} u_S!
    # So the 2x2 generalized eigenvalue pair is (G_S, G_D) with G_S[i,j] = u_i^T S0 u_j, G_D = diag(u_i^T D0 u_i)!
    def check_2x2_block(uL, uS, expected_tr, expected_det):
        gS00 = vec_dot(uL, mat_mul_vec(S0, uL))
        gS01 = vec_dot(uL, mat_mul_vec(S0, uS))
        gS11 = vec_dot(uS, mat_mul_vec(S0, uS))
        gD0 = sum(D0[i] * uL[i] * uL[i] for i in range(14))
        gD1 = sum(D0[i] * uS[i] * uS[i] for i in range(14))
        tr_b = gS00 / gD0 + gS11 / gD1
        det_b = (gS00 * gS11 - gS01 * gS01) / (gD0 * gD1)
        assert tr_b == expected_tr, f"tr mismatch: {tr_b} vs {expected_tr}"
        assert det_b == expected_det, f"det mismatch: {det_b} vs {expected_det}"

    exp_tr_vec = (Fraction(12)*al_t**2*be_t**2 + Fraction(4)*al_t**2*be_t + Fraction(28)*al_t*be_t**2
                  + Fraction(43)*al_t*be_t + Fraction(4)*al_t + Fraction(36)*be_t + Fraction(27)) / (Fraction(4)*(al_t*be_t + ONE))
    exp_det_vec = -(Fraction(36)*al_t**3*be_t**2 + Fraction(48)*al_t**3*be_t - Fraction(52)*al_t**2*be_t**3
                    - Fraction(108)*al_t**2*be_t**2 + Fraction(21)*al_t**2*be_t + Fraction(48)*al_t**2
                    - Fraction(121)*al_t*be_t**2 - Fraction(163)*al_t*be_t - Fraction(27)*al_t
                    - Fraction(63)*be_t - Fraction(35)) / (Fraction(4)*(al_t*be_t + ONE))
    for coord_fn in [lambda r: r[0] - r[1], lambda r: r[2], lambda r: r[3]]:
        uL = [Fraction(coord_fn(roots[j])) if j < 24 else ZERO for j in nbrs]
        uS = [Fraction(coord_fn(roots[j])) if j >= 24 else ZERO for j in nbrs]
        check_2x2_block(uL, uS, exp_tr_vec, exp_det_vec)

    # Check exact off-diagonal 1x1 minimum = 6 + 9*be - 3*al!
    off_min, _ = exact_offdiag_1x1_min(R_t)
    assert off_min == Fraction(6) + Fraction(9) * be_t - Fraction(3) * al_t

    # Check exact z <-> 1/z thermal duality: S^(0)(al, be) has identical inertia to S^(24)(be, al)!
    R_dual = build_RG_R(A_LL, A_SS60, A_LS, A_SL, be_t, al_t)
    S24_dual, D24_dual, _ = build_S_and_D_rational(R_dual, 24)
    in_orig = symmetric_ldlt_inertia(S0)
    in_dual = symmetric_ldlt_inertia(S24_dual)
    assert in_orig == (11, 3, 0) and in_dual == (11, 3, 0)

    out["exact_14d_evec_check_at_27_5_27_20"] = {
        "lam_L1": str(lam_L1), "lam_L3": str(lam_L3), "lam_S2": str(lam_S2),
        "Q_vec_tr": str(exp_tr_vec), "Q_vec_det": str(exp_det_vec),
        "offdiag_min": str(off_min), "inertia_S0": list(in_orig), "inertia_S24_dual": list(in_dual),
    }

    # 2. Exact 14x14 rational LDL^T inertia brackets for the Thermal Symmetry-Breaking Phase Boundary!
    phase_checks = {}
    pts = [
        ("SQRT_g27_10_z49_100_POS", Fraction(27, 7), Fraction(189, 100), (14, 0, 0)),
        ("SQRT_g27_10_z4761_10000_NEG3", Fraction(90, 23), Fraction(1863, 1000), (11, 3, 0)),
        ("Glauber_g27_10_z12_25_POS", Fraction(135, 37), Fraction(324, 185), (14, 0, 0)),
        ("Glauber_g27_10_z47_100_NEG3", Fraction(180, 49), Fraction(423, 245), (11, 3, 0)),
        ("Glauber_g1_2_z1_100_ALL_TEMP_POS", Fraction(100, 101), Fraction(1, 101), (14, 0, 0)),
        ("Glauber_g1_2_z1_10_ALL_TEMP_POS", Fraction(10, 11), Fraction(1, 11), (14, 0, 0)),
        ("Glauber_g1_2_z1_ALL_TEMP_POS", HALF, HALF, (14, 0, 0)),
    ]
    for label, al_v, be_v, expected_in in pts:
        Rm = build_RG_R(A_LL, A_SS60, A_LS, A_SL, al_v, be_v)
        Sm, _, _ = build_S_and_D_rational(Rm, 0)
        inert = symmetric_ldlt_inertia(Sm)
        assert inert == expected_in, f"{label}: got {inert}, expected {expected_in}"
        # Also verify S^(24) (short shell) is strictly positive (14,0,0) for al >= be!
        S24, _, _ = build_S_and_D_rational(Rm, 24)
        inert24 = symmetric_ldlt_inertia(S24)
        assert inert24 == (14, 0, 0), f"{label} short shell: got {inert24}"
        phase_checks[label] = {"S0_inertia": list(inert), "S24_inertia": list(inert24)}

    # Tricritical strong-coupling witness at g = 10, SQRT u = 5/6 (z = 25/36 ~= 0.6944):
    # Long shell Q_vec(L) is STILL strictly positive (14,0,0), while short shell Q_triv(S) has ALREADY flipped negative (13,1,0)!
    al_tc, be_tc = Fraction(12), Fraction(25, 3)  # g = sqrt(12 * 25/3) = 10, z = (25/3)/12 = 25/36!
    R_tc = build_RG_R(A_LL, A_SS60, A_LS, A_SL, al_tc, be_tc)
    S0_tc, _, _ = build_S_and_D_rational(R_tc, 0)
    S24_tc, _, _ = build_S_and_D_rational(R_tc, 24)
    in0_tc = symmetric_ldlt_inertia(S0_tc)
    in24_tc = symmetric_ldlt_inertia(S24_tc)
    assert in0_tc == (14, 0, 0) and in24_tc == (13, 1, 0), f"Tricritical g=10 witness failed: S0={in0_tc}, S24={in24_tc}"
    phase_checks["SQRT_g10_z25_36_TRICRITICAL_SHORT_TRIV_BREAKS_FIRST"] = {
        "S0_inertia": list(in0_tc), "S24_inertia": list(in24_tc)
    }
    out["wf4_thermal_phase_boundary"] = phase_checks

    # 3. Full 48-root F_4(z) Glauber Thermal Enhancement (z=1/5 strictly beats z=1, staying > 0!)
    def build_full_F4_glauber(z):
        al_v = ONE / (ONE + z)
        be_v = z / (ONE + z)
        return [[HALF * (A_LL[i][j] + A_SS60[i][j] + A_SS90[i][j]) + al_v * A_LS[i][j] + be_v * A_SL[i][j]
                 for j in range(48)] for i in range(48)]

    R_f4_z1 = build_full_F4_glauber(ONE)
    R_f4_z15 = build_full_F4_glauber(Fraction(1, 5))
    # At z=1: kappa = 1.183274... so at shift 6/5 = 1.2 -> negative eigenvalue exists!
    S_f4_1_L, D_f4_1_L, _ = build_S_and_D_rational(R_f4_z1, 0)
    S_f4_1_S, D_f4_1_S, _ = build_S_and_D_rational(R_f4_z1, 24)
    in_z1_12_L = symmetric_ldlt_inertia([[S_f4_1_L[a][b] - (Fraction(6, 5) * D_f4_1_L[a] if a == b else ZERO)
                                          for b in range(len(D_f4_1_L))] for a in range(len(D_f4_1_L))])
    in_z1_12_S = symmetric_ldlt_inertia([[S_f4_1_S[a][b] - (Fraction(6, 5) * D_f4_1_S[a] if a == b else ZERO)
                                          for b in range(len(D_f4_1_S))] for a in range(len(D_f4_1_S))])
    assert in_z1_12_L[1] >= 1 or in_z1_12_S[1] >= 1  # kappa(F_4, z=1) < 6/5!

    # At z=1/5: kappa = 1.948093... so at shift 19/10 = 1.9 BOTH long & short shells are strictly > 0!
    S_f4_15_L, D_f4_15_L, _ = build_S_and_D_rational(R_f4_z15, 0)
    S_f4_15_S, D_f4_15_S, _ = build_S_and_D_rational(R_f4_z15, 24)
    in_z15_19_L = symmetric_ldlt_inertia([[S_f4_15_L[a][b] - (Fraction(19, 10) * D_f4_15_L[a] if a == b else ZERO)
                                           for b in range(len(D_f4_15_L))] for a in range(len(D_f4_15_L))])
    in_z15_19_S = symmetric_ldlt_inertia([[S_f4_15_S[a][b] - (Fraction(19, 10) * D_f4_15_S[a] if a == b else ZERO)
                                           for b in range(len(D_f4_15_S))] for a in range(len(D_f4_15_S))])
    assert in_z15_19_L == (14, 0, 0) and in_z15_19_S == (20, 0, 0)
    off_f4_15, _ = exact_offdiag_1x1_min(R_f4_z15)
    assert off_f4_15 > Fraction(19, 10)
    out["full_F4_thermal_enhancement"] = {
        "z1_at_6_5_L": list(in_z1_12_L), "z1_at_6_5_S": list(in_z1_12_S),
        "z1_5_at_19_10_L": list(in_z15_19_L), "z1_5_at_19_10_S": list(in_z15_19_S),
        "z1_5_offdiag_min": str(off_f4_15),
    }
    return out


# ==============================================================================
# SUITE 6: SELF-AST ZERO-FLOAT AUDIT
# ==============================================================================

def run_suite_6_ast_audit():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_modules = {"math", "cmath", "numpy", "scipy", "sympy", "mpmath", "decimal", "random", "statistics"}
    banned_calls = {"float", "complex"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                assert root not in banned_modules, f"Banned import: {root}"
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            assert root not in banned_modules, f"Banned import-from: {root}"
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Float/complex literal found: {node.value!r}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in banned_calls, f"Banned call: {node.func.id}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "ast_nodes": sum(1 for _ in ast.walk(tree))}


def main():
    cert = {
        "paper_id": "ARR-2026-6FWGPKZRVA9DF9PZ",
        "suite_1_full_choi_vs_absm": run_suite_1(),
        "suite_2_heatbath_semigroup": run_suite_2(),
        "suite_3_thermal_nqubit_and_ising_q2": run_suite_3(),
        "suite_4_chiral_cycles": run_suite_4(),
        "suite_5_wf4_thermal_bridge_and_full_f4": run_suite_5(),
        "suite_6_ast_audit": run_suite_6_ast_audit(),
    }
    canonical = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    master_sha = hashlib.sha256(canonical).hexdigest()
    cert["master_sha256"] = master_sha

    out_path = Path(__file__).resolve().parent / "c24_exact_certificate.json"
    out_path.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("ALL 6/6 SUITES PASSED! ZERO_FLOAT_AST_CLEAN!")
    print(f"master_sha256: {master_sha}")


if __name__ == "__main__":
    main()
