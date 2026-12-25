# 3D Polynomial Semilinear Elliptic Calderón: Global, Local Partial-Data (`Γ × Γ`), and Disjoint Opposite-Face (`F_+ × F_-`) Uniqueness & Stability (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of the inverse boundary value problem for 3D polynomial semilinear elliptic PDEs `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0` on `Q_L = (-L/2, L/2)³` in realizable weak `H¹(Q_L) ∩ C(closedBox3 L)` energy space via higher-order linearization (Feizmohammadi–Oksanen 2020; Lassas–Liimatainen–Lin–Salo 2021):

1. **`poly_semilinear_calderon_simultaneous_uniqueness_3d`** & **`poly_semilinear_calderon_log_stability_3d`**: Simultaneous inductive uniqueness of all continuous signed coefficients `a_2, ..., a_N` and uniform `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` stability.
2. **`partialData_poly_semilinear_simultaneous_uniqueness_3d`** & **`partialData_poly_semilinear_interior_log_stability_3d`**: Local partial-data (`Γ × Γ`, both Dirichlet traces and Neumann tests vanishing on the inaccessible face `{x₀ = -L/2}`) simultaneous uniqueness and `O((log(1/δ))^{-2/5})` interior `H⁻¹(Q_L)` stability.
3. **`disjointFace_poly_semilinear_simultaneous_uniqueness_3d`** & **`disjointFace_poly_semilinear_doubleLog_stability_3d`**: **Disjoint single-face opposite-face (`F_+ × F_-`, `dist(F_+, F_-) = L > 0`)** simultaneous uniqueness and uniform `O((log log(1/δ))^{-1/5})` double-logarithmic weighted `H⁻¹(Q_L)` stability for all `0 < δ ≤ 1/27` — overcoming the disjoint-patch obstruction of the linear Calderón problem.
4. **`concrete_disjointFace_poly_semilinear_witness_3d`**: Degree-3 pair `a = (w, w)` vs `b = (w, 0)` on `Q_1` certifying all hypotheses, realizable small weak `H¹ ∩ C` solutions on `F_+ × F_-` with strictly unequal DtN pairings, strictly positive weighted `H⁻¹` integral against `dirSine3D 1 ![0, 0, 0]`, and the quantitative double-logarithmic lower bound.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
