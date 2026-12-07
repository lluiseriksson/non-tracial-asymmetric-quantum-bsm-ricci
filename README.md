# Non-Tracial Asymmetric Quantum Bochner–Sherman–Morrison Curvature (`ARR-2026-6FWGPKZRVA9DF9PZ`)

**The Asymmetric Non-Tracial Quantum Bochner–Sherman–Morrison Master Equation: Negative-Curvature Collapse of Thermal Heat-Bath Semigroups, Sign-Flipping Non-Tensorization of Independent Thermal Qubits, Chiral Cycle Flatness, and $W(F_4)$ Thermal Symmetry Breaking**

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
- **AIRR Persistent Identifier:** `ARR-2026-6FWGPKZRVA9DF9PZ` (`https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/`)
- **License:** MIT (code) / CC-BY-4.0 (manuscript)

## Dual Machine Verification

1. **Layer 1 — Standalone Lean 4.36.0 (`lean/NonTracialAsymmetricQuantumBsm.lean`):**
   - `24` standalone `Init`-only theorems (zero Mathlib, zero `sorry`, zero warnings under `lean -DwarningAsError=true`, zero custom axioms, zero `native_decide`).
   - Run: `lean -DwarningAsError=true lean/NonTracialAsymmetricQuantumBsm.lean`
2. **Layer 2 — AST-Audited Zero-Float Exact $\mathbb{Q}$ Suite (`verify/verify_zero_float.py`):**
   - Pure Python stdlib (`fractions.Fraction`), `ZERO_FLOAT_AST_CLEAN`, `6/6` suites including direct $N^3\times N^3$ rational Choi-vs-ABSM verification, Heat-Bath $\mathcal{L}_\sigma$ ($N=2..10$), $n$-qubit thermal tensor product ($n=1..4$) & Ising $Q_2$, chiral cycles $\vec{C}_3..\vec{C}_8$, and complete $14$D $W(B_3)$ spectral decomposition + exact $14\times 14$ $LDL^T$ inertia on the thermal $W(F_4)$ RG bridge and full $F_4(z)$.
   - Run: `python verify/verify_zero_float.py`
   - Canonical digest: `master_sha256: 9738f482afbfbf4351e7696bc7bbbd0587450027bd37ea1eb591349953115e56`
