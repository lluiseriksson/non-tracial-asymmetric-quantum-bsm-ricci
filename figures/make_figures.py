#!/usr/bin/env python3
"""Generate publication-grade Type-42 vector figures for Cycle 24 (ARR-2026-6FWGPKZRVA9DF9PZ)."""
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
})

OUT = Path(__file__).resolve().parent


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), dpi=220)
    fig.subplots_adjust(left=0.068, right=0.985, top=0.89, bottom=0.145, wspace=0.25)

    # --- Panel (a): Heat-Bath Semigroup L_sigma ---
    colors = {2: "#1b9e77", 3: "#2b6cb0", 4: "#d95f02", 5: "#7570b3", 10: "#c53030"}
    for N in [2, 3, 4, 5, 10]:
        p = np.linspace(1.0 / N, 0.998, 600)
        q = (1.0 - p) / (N - 1)
        S = 1.0 / (p * (1.0 - p)) + (N - 1) / (q * (1.0 - q))
        kap = 0.5 - p + 2.0 / ((1.0 - p) * S)
        lw = 2.0 if N in (2, 3, 10) else 1.6
        ax1.plot(p, kap, color=colors[N], lw=lw, label=rf"$N={N}$" + (" (qubit)" if N == 2 else ""))
        # Mark tracial maximum at p = 1/N
        ku = 0.5 - 1.0 / N + 2.0 / (N * N)
        ax1.scatter([1.0 / N], [ku], color=colors[N], s=26, zorder=5, edgecolor="white", linewidth=0.6)

    ax1.axhline(0.0, color="#333333", lw=0.9, ls="--", zorder=2)
    ax1.axhline(-0.5, color="#8b0000", lw=1.1, ls=":", zorder=2)
    ax1.axvline(0.5, color="#718096", lw=0.85, ls="-.", zorder=2)
    ax1.axhspan(-0.56, 0.0, color="#fed7d7", alpha=0.28, zorder=0)

    ax1.text(0.515, 0.42, r"$\pi_{\max} \leq \frac{1}{2} \Rightarrow \kappa > 0$", fontsize=8.0, color="#4a5568")
    ax1.annotate(
        r"Tracial global max $\sigma = I/N$",
        xy=(1.0 / 3.0, 7.0 / 18.0), xytext=(0.08, 0.49),
        fontsize=8.0, color="#2b6cb0",
        arrowprops=dict(arrowstyle="->", color="#2b6cb0", lw=0.9),
    )
    ax1.annotate(
        r"Hierarchical infimum $-\frac{1}{2}$ ($\forall N \geq 3$)",
        xy=(0.95, -0.50), xytext=(0.38, -0.455),
        fontsize=8.0, color="#8b0000",
        arrowprops=dict(arrowstyle="->", color="#8b0000", lw=0.9),
    )
    ax1.text(0.08, -0.14, r"Negative phase ($\kappa_{\mathrm{BE}}^{\mathrm{cb}} < 0$)",
             fontsize=8.2, color="#9b2c2c", fontweight="bold")

    ax1.set_xlim(0.05, 1.01)
    ax1.set_ylim(-0.56, 0.58)
    ax1.set_xlabel(r"Ground-state population $p = \pi_{\max}$ (2-level Gibbs state)")
    ax1.set_ylabel(r"Complete curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{K_N(\pi)})$")
    ax1.set_title(r"(a) Dephasing-Free $\mathcal{L}_{K_N(\pi)}$: Tracial Max & $-\frac{1}{2}$ Collapse", pad=8)
    ax1.grid(True, alpha=0.22, lw=0.5)
    ax1.legend(loc="lower left", bbox_to_anchor=(0.01, 0.14), frameon=True, framealpha=0.92, ncol=2)

    # --- Panel (b): Secularized Thermal Hypercube L_{Q_n}(a,b) vs. Tensor Product L_tens ---
    r = np.linspace(1.0, 14.0, 600)
    k1 = 0.5 * (1.0 + r)
    k2 = np.minimum(0.5 * np.ones_like(r), 2.5 - 0.5 * r)
    k3 = np.minimum(0.5 - 0.25 * r, 3.5 - 0.5 * r)
    k4 = np.minimum(0.5 - 0.375 * r, 4.5 - 0.5 * r)
    k_ising = np.minimum(1.0 - 0.5 * r, 3.0 - r)

    ax2.plot(r, k1, color="#1b9e77", lw=2.0, label=r"Tensor $\mathcal{L}_{\mathrm{tens}}$ (all $n$): $(1+b/a)/2 > 0$")
    ax2.plot(r, k2, color="#2b6cb0", lw=2.0, label=r"Secularized $\mathcal{L}_{Q_2}$: $\min(\frac{1}{2}, \frac{5}{2}-\frac{b}{2a})$")
    ax2.plot(r, k3, color="#d95f02", lw=2.0, label=r"Secularized $\mathcal{L}_{Q_3}$: Cartan $2$, kink $12$")
    ax2.plot(r, k4, color="#7570b3", lw=1.8, label=r"Secularized $\mathcal{L}_{Q_4}$: Cartan $8/7$")
    ax2.plot(r, k_ising, color="#c53030", lw=1.8, ls="--", label=r"Ising $Q_2$: $\beta_c=\frac{1}{2}\ln 2$, $\beta_\times=\ln 2$")

    ax2.axhline(0.0, color="#333333", lw=0.9, ls="--", zorder=2)
    ax2.axhspan(-5.8, 0.0, color="#fed7d7", alpha=0.25, zorder=0)

    # Highlight critical zero-crossings & coherence kinks
    ax2.scatter([5.0], [0.0], color="#2b6cb0", s=34, zorder=6, edgecolor="white", lw=0.7)
    ax2.scatter([2.0, 12.0], [0.0, -2.5], color="#d95f02", s=34, zorder=6, edgecolor="white", lw=0.7)
    ax2.scatter([8.0 / 7.0], [0.0], color="#7570b3", s=32, zorder=6, edgecolor="white", lw=0.7)
    ax2.scatter([4.0], [-1.0], color="#c53030", s=34, zorder=6, edgecolor="white", lw=0.7)

    ax2.annotate(
        r"$n=2$ coh. zero ($b/a=5$)",
        xy=(5.0, 0.0), xytext=(2.8, 1.15),
        fontsize=7.9, color="#2b6cb0",
        arrowprops=dict(arrowstyle="->", color="#2b6cb0", lw=0.85),
    )
    ax2.annotate(
        r"$n=3$ kink ($b/a=12$)",
        xy=(12.0, -2.5), xytext=(9.2, -1.05),
        fontsize=7.9, color="#d95f02",
        arrowprops=dict(arrowstyle="->", color="#d95f02", lw=0.85),
    )
    ax2.annotate(
        r"Ising $Q_2$ kink ($b/a=4$)",
        xy=(4.0, -1.0), xytext=(1.25, -4.45),
        fontsize=7.9, color="#c53030",
        arrowprops=dict(arrowstyle="->", color="#c53030", lw=0.85),
    )

    ax2.set_xlim(1.0, 14.0)
    ax2.set_ylim(-5.6, 3.6)
    ax2.set_xlabel(r"Boltzmann rate ratio $b/a = e^{\beta\Delta}$ (or $e^{2\beta}$ for Ising $Q_2$)")
    ax2.set_ylabel(r"Normalized curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}} / a$")
    ax2.set_title(r"(b) Secularized $\mathcal{L}_{Q_n}(a,b)$ Collapse vs. Tensor $\mathcal{L}_{\mathrm{tens}}$", pad=8)
    ax2.grid(True, alpha=0.22, lw=0.5)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.5)

    for ext in ("pdf", "png"):
        fig.savefig(OUT / f"fig1_heatbath_collapse_and_nqubit_nontensorization.{ext}")
    plt.close(fig)


def P_vec_val(al, be):
    return -(36*al**3*be**2 + 48*al**3*be - 52*al**2*be**3 - 108*al**2*be**2
             + 21*al**2*be + 48*al**2 - 121*al*be**2 - 163*al*be - 27*al - 63*be - 35)


def N_triv_short_val(al, be):
    # Short-shell det Q_triv(be, al) numerator
    return (2592*be**4*al**3 + 2592*be**4*al**2 - 2556*be**3*al**4 + 4356*be**3*al**3
            + 7560*be**3*al**2 + 3456*be**3*al - 3387*be**2*al**3 + 8100*be**2*al**2
            + 3462*be**2*al + 864*be**2 + 683*be*al**2 + 2592*be*al + 222*be + 666*al)


def solve_zc_sqrt(g):
    lo, hi = 1e-5, 1.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if P_vec_val(g / mid, g * mid) < 0.0:
            lo = mid
        else:
            hi = mid
    u = 0.5 * (lo + hi)
    return u * u


def solve_zc_triv_sqrt(g):
    if N_triv_short_val(g / 1e-4, g * 1e-4) >= 0.0:
        return None
    lo, hi = 1e-4, 1.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if N_triv_short_val(g / mid, g * mid) < 0.0:
            lo = mid
        else:
            hi = mid
    u = 0.5 * (lo + hi)
    return u * u


def solve_zc_glauber(g):
    if P_vec_val(2.0 * g, 0.0) >= 0.0:
        return None
    lo, hi = 1e-8, 1.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if P_vec_val(2.0 * g / (1.0 + mid), 2.0 * g * mid / (1.0 + mid)) < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), dpi=220)
    fig.subplots_adjust(left=0.068, right=0.985, top=0.89, bottom=0.145, wspace=0.25)

    # --- Panel (a): Driven Non-Reversible Chiral Cycles C_n(p, 1-p) ---
    p = np.linspace(0.0005, 0.9995, 800)
    s = p * (1.0 - p)
    tr3 = (3.0 + 5.0 * s) / (6.0 * s)
    det3 = 0.75 * (2.0 - s)
    lam3 = 0.5 * (tr3 - np.sqrt(np.maximum(0.0, tr3**2 - 4.0 * det3)))

    tr4 = (1.0 + 6.0 * s) / (4.0 * (1.0 - 2.0 * s))
    det4 = 2.0 * s**2 / (1.0 - 2.0 * s)
    lam4 = 0.5 * (tr4 - np.sqrt(np.maximum(0.0, tr4**2 - 4.0 * det4)))

    ax1.plot(p, lam3, color="#2b6cb0", lw=2.2, label=r"$\vec{C}_3(p,1-p)$ (peak $\frac{7}{12}$, $\sim 3pq$)")
    ax1.plot(p, lam4, color="#d95f02", lw=2.2, label=r"$\vec{C}_4(p,1-p)$ (peak $\frac{1}{4}$, $\sim 8p^2q^2$)")
    ax1.plot([0.0, 1.0], [0.0, 0.0], color="#1b9e77", lw=2.3, ls="-", label=r"$\vec{C}_n(p,1-p)$, $\forall n \geq 5$: $\kappa \equiv 0$")
    ax1.scatter([0.5, 0.5], [7.0 / 12.0, 0.25], color=["#2b6cb0", "#d95f02"], s=36, zorder=6, edgecolor="white", lw=0.7)
    ax1.scatter([0.0, 1.0], [0.0, 0.0], color="#333333", s=34, zorder=7)

    ax1.annotate(
        r"Reversible max $p=\frac{1}{2}$: $\frac{7}{12}$",
        xy=(0.5, 7.0 / 12.0), xytext=(0.56, 0.61),
        fontsize=8.0, color="#2b6cb0",
        arrowprops=dict(arrowstyle="->", color="#2b6cb0", lw=0.85),
    )
    ax1.annotate(
        r"Quadratic collapse $\sim 8p^2q^2$",
        xy=(0.24, 0.165), xytext=(0.30, 0.125),
        fontsize=7.8, color="#d95f02",
        arrowprops=dict(arrowstyle="->", color="#d95f02", lw=0.85),
    )
    ax1.annotate(
        r"Unidirectional $p=1$ ($\rho_i=0$): $\kappa=0$",
        xy=(0.99, 0.004), xytext=(0.26, 0.035),
        fontsize=7.8, color="#2d3748",
        arrowprops=dict(arrowstyle="->", color="#2d3748", lw=0.85),
    )

    ax1.set_xlim(-0.02, 1.02)
    ax1.set_ylim(-0.04, 0.68)
    ax1.set_xlabel(r"Forward transition probability $p$ ($q = 1 - p$)")
    ax1.set_ylabel(r"Complete curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\vec{C}_n(p, 1-p))$")
    ax1.set_title(r"(a) Chiral Curvature Collapse & All-$n\geq 5$ Flatness on $\vec{C}_n$", pad=8)
    ax1.grid(True, alpha=0.22, lw=0.5)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.9)

    # --- Panel (b): Thermal Phase Diagram of Self-Dual W(F_4) RG Bridge G_RG(F_4; g, z) ---
    gs = np.linspace(0.12, 8.0, 420)
    zc_vec = np.array([solve_zc_sqrt(g) for g in gs])
    zc_triv = np.array([solve_zc_triv_sqrt(g) if solve_zc_triv_sqrt(g) is not None else 0.0 for g in gs])
    zc_eff = np.maximum(zc_vec, zc_triv)

    ax2.plot(gs, zc_vec, color="#2b6cb0", lw=2.0, label=r"SQRT $Q_{\mathrm{vec}}(L)=0$ ($\to\frac{9}{13}$)")
    ax2.plot(gs, 1.0 / zc_vec, color="#2b6cb0", lw=1.6, ls="-", alpha=0.75)

    mask_t = zc_triv > 0.01
    ax2.plot(gs[mask_t], zc_triv[mask_t], color="#c53030", lw=2.0, ls="-.", label=r"SQRT $Q_{\mathrm{triv}}(S)=0$ ($\to\frac{71}{72}$)")
    ax2.plot(gs[mask_t], 1.0 / zc_triv[mask_t], color="#c53030", lw=1.6, ls="-.", alpha=0.75)

    ax2.fill_between(gs, zc_eff, np.minimum(1.0 / zc_eff, 2.6), color="#bee3f8", alpha=0.45, zorder=1)

    g_star = (27.0 + math.sqrt(7449.0)) / 192.0
    gs_gl = np.linspace(g_star + 1e-3, 8.0, 320)
    zc_gl = np.array([solve_zc_glauber(g) for g in gs_gl])
    ax2.plot(gs_gl, zc_gl, color="#d95f02", lw=1.7, ls="--", label=r"Glauber $Q_{\mathrm{vec}}(L)=0$")

    ax2.axhline(1.0, color="#2f855a", lw=0.9, ls=":", zorder=2)
    ax2.axvline(g_star, color="#d95f02", lw=0.9, ls=":", zorder=2)
    ax2.axvline(2.7, color="#6b46c1", lw=0.95, ls=":", zorder=2)

    # Mark dipole peak g=2.7 and tricritical crossover g_cross ~= 4.42
    zc_27 = solve_zc_sqrt(2.7)
    idx_cross = int(np.argmin(np.abs(zc_vec[mask_t] - zc_triv[mask_t])))
    g_cross = float(gs[mask_t][idx_cross])
    z_cross = float(zc_vec[mask_t][idx_cross])
    ax2.scatter([2.7, g_cross], [zc_27, z_cross], color=["#6b46c1", "#9b2c2c"], s=36, zorder=7, edgecolor="white", lw=0.7)

    ax2.text(2.85, 1.06, r"Positive RG phase ($\kappa > 0$, $z \leftrightarrow 1/z$)",
             fontsize=7.8, color="#2c5282", fontweight="bold")
    ax2.annotate(
        r"$g_{\mathrm{Glauber}}^* \approx 0.590$" + "\n(all-$T$ positive)",
        xy=(g_star, 0.08), xytext=(0.82, 1.32),
        fontsize=7.4, color="#c05621",
        arrowprops=dict(arrowstyle="->", color="#c05621", lw=0.85),
    )
    ax2.annotate(
        r"Dipole $g=\frac{27}{10}$ ($z_c\approx 0.483$)",
        xy=(2.7, zc_27), xytext=(1.75, 0.075),
        fontsize=7.4, color="#553c9a",
        arrowprops=dict(arrowstyle="->", color="#553c9a", lw=0.85),
    )
    ax2.annotate(
        rf"Tricritical $g_{{\times}}\approx {g_cross:.2f}$",
        xy=(g_cross, z_cross), xytext=(4.85, 0.28),
        fontsize=7.5, color="#9b2c2c", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#9b2c2c", lw=0.85),
    )

    ax2.set_xlim(0.12, 8.0)
    ax2.set_ylim(0.0, 2.55)
    ax2.set_xlabel(r"Inter-shell RG coupling $g$")
    ax2.set_ylabel(r"Boltzmann ratio $z = \pi_L / \pi_S = e^{-\beta\Delta}$")
    ax2.set_title(r"(b) $W(F_4)$ RG Bridge: $Q_{\mathrm{vec}}(L)$ vs. $Q_{\mathrm{triv}}(S)$ Crossover", pad=8)
    ax2.grid(True, alpha=0.22, lw=0.5)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.3)

    for ext in ("pdf", "png"):
        fig.savefig(OUT / f"fig2_chiral_cycles_and_wf4_thermal_phase_diagram.{ext}")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("GENERATED BOTH CYCLE 24 FIGURES (PDF + PNG, Type-42 TrueType)")
