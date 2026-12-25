/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: 3D Polynomial Semilinear Elliptic Calderón — Global, Local Partial-Data (`Γ × Γ`), and Disjoint Opposite-Face (`F_+ × F_-`) Uniqueness & Quantitative Stability
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace SemilinearEllipticCalderon3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

def closedBox3 (L : ℝ) : Set R3 :=
  boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))

noncomputable def dirDerivR {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℝ) (x : Rd d) : ℝ :=
  fderiv ℝ f x (b j)

noncomputable def h1BoxNormSmooth (L : ℝ) (g : R3 → ℝ) : ℝ :=
  Real.sqrt ((∫ x in boxSetND b3 L, (g x) ^ 2) +
    (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec g x i) ^ 2))

def polyNonlin (N : ℕ) (a : ℕ → R3 → ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  ∑ k ∈ Finset.Icc 2 N, a k x * (v x) ^ k

noncomputable def semilinBilin (L : ℝ) (N : ℕ) (a : ℕ → R3 → ℝ) (u : R3 → ℝ)
    (U H : H1Ambient L) : ℝ :=
  ∫ x, (dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
          (fun j : Fin 3 => (H x : EuclideanSpace ℝ (Fin 4)) j.succ) +
        polyNonlin N a u x * (H x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L)

def IsWeakH1PolySemilinearSol (L : ℝ) (N : ℕ) (a : ℕ → R3 → ℝ) (g u : R3 → ℝ)
    (U : H1Ambient L) : Prop :=
  Continuous u ∧ U ∈ H1Box3 L ∧
  (fun x => (U x : EuclideanSpace ℝ (Fin 4)) 0) =ᵐ[μBox3 L] u ∧
  (∀ G : H1Ambient L, IsH1Jet L g G → U - G ∈ H10Box3 L) ∧
  (∀ E ∈ H10Box3 L, semilinBilin L N a u U E = 0)

def HasWeakH1PolyDtNClose (L : ℝ) (N : ℕ) (a b : ℕ → R3 → ℝ) (r : ℝ)
    (P_D P_N : (R3 → ℝ) → Prop) (δ : ℝ) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h → P_D g → P_N h →
    ∀ (u₁ u₂ : R3 → ℝ) (U₁ U₂ H : H1Ambient L),
      IsH1Jet L h H →
      IsWeakH1PolySemilinearSol L N a g u₁ U₁ → (∀ x ∈ closedBox3 L, |u₁ x| ≤ r) →
      IsWeakH1PolySemilinearSol L N b g u₂ U₂ → (∀ x ∈ closedBox3 L, |u₂ x| ≤ r) →
      |semilinBilin L N a u₁ U₁ H - semilinBilin L N b u₂ U₂ H| ≤ δ * h1BoxNormSmooth L h

def VanishesNegFace0 (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, x 0 = -L / 2 → g x = 0

def VanishesOffTopFace (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 0 = -L / 2 ∨ x 1 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → g x = 0

def VanishesOffBotFace (L : ℝ) (h : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 0 = L / 2 ∨ x 1 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → h x = 0

noncomputable def dirSine1D (L : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (Real.pi * ((k : ℝ) + 1) * (t + L / 2) / L)

noncomputable def dirSine3D (L : ℝ) (n : Fin 3 → ℕ) (x : R3) : ℝ :=
  dirSine1D L (n 0) (x 0) * dirSine1D L (n 1) (x 1) * dirSine1D L (n 2) (x 2)

noncomputable def faceHarmFreq (L : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (Real.pi / L) * Real.sqrt (((n₁ : ℝ) + 1) ^ 2 + ((n₂ : ℝ) + 1) ^ 2)

noncomputable def topFaceHarm (L : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
    dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)

/-- **Theorem 1 (Global Simultaneous Inductive Uniqueness — Track E Rungs 1–2):**
Small-data weak `H¹ ∩ C` DtN equality (`δ = 0`) for `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0` on `Q_L`
simultaneously determines ALL continuous signed coefficients `a_k = b_k` (`2 ≤ k ≤ N`) on `closedBox3 L`. -/
theorem poly_semilinear_calderon_simultaneous_uniqueness_3d {L M_a : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
      HasWeakH1PolyDtNClose L N a b r (fun _ => True) (fun _ => True) 0 →
      ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  sorry

/-- **Theorem 2 (Global `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` Logarithmic Stability — Track E Rung 2):**
Assuming agreement below order `k` (`2 ≤ k ≤ N`), `δ`-close (`0 < δ ≤ 1/4`) small-data weak `H¹ ∩ C`
DtN maps imply uniform `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` stability for `a_k - b_k`. -/
theorem poly_semilinear_calderon_log_stability_3d {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∀ (a b : ℕ → R3 → ℝ),
        (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
        (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
        (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
        (∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x) →
        HasWeakH1PolyDtNClose L N a b r (fun _ => True) (fun _ => True) δ →
        ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → (∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) →
          |∫ x in boxSetND b3 L, (a k x - b k x) * φ x| ≤
            C * (Real.log (1 / δ))⁻¹ * h1BoxNormSmooth L φ := by
  sorry

/-- **Theorem 3 (Local Partial-Data `Γ × Γ` Simultaneous Uniqueness — Track E Rung 3):**
Equal weak `H¹ ∩ C` DtN pairings restricted ONLY to Dirichlet traces `g` and Neumann tests `h` BOTH
vanishing on the inaccessible flat face `{x 0 = -L / 2}` uniquely determine all `a_k = b_k` (`2 ≤ k ≤ N`). -/
theorem partialData_poly_semilinear_simultaneous_uniqueness_3d {L M_a : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
      HasWeakH1PolyDtNClose L N a b r (VanishesNegFace0 L) (VanishesNegFace0 L) 0 →
      ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  sorry

/-- **Theorem 4 (Local Partial-Data `Γ × Γ` `O((log(1/δ))^{-2/5})` Interior `H⁻¹(Q_L)` Stability — Track E Rung 4):**
For `0 < η`, `δ`-close (`0 < δ ≤ 1/4`) `Γ × Γ` weak `H¹ ∩ C` DtN maps imply uniform
`O((log(1/δ))^{-2/5})` `H⁻¹(Q_L)` stability for `a_k - b_k` against any `C²` test `φ` supported in
`Q_L ∩ {x 0 > -L / 2 + η}`. -/
theorem partialData_poly_semilinear_interior_log_stability_3d {L M_a M_da η : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da) (hη : 0 < η) {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∀ (a b : ℕ → R3 → ℝ),
        (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
        (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
        (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
        ContDiff ℝ 1 (a k) → ContDiff ℝ 1 (b k) →
        (∀ x ∈ closedBox3 L, |dirDerivR b3 0 (a k) x| ≤ M_da) →
        (∀ x ∈ closedBox3 L, |dirDerivR b3 0 (b k) x| ≤ M_da) →
        (∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x) →
        HasWeakH1PolyDtNClose L N a b r (VanishesNegFace0 L) (VanishesNegFace0 L) δ →
        ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ →
          (∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) →
          (∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) →
          |∫ x in boxSetND b3 L, (a k x - b k x) * φ x| ≤
            C * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) * h1BoxNormSmooth L φ := by
  sorry

/-- **Theorem 5 (Disjoint Opposite-Face `F_+ × F_-` Simultaneous Uniqueness — Track F Rung 1):**
Breaking the disjoint-patch obstruction of the linear Calderón problem: equal weak `H¹ ∩ C` DtN pairings
tested ONLY for Dirichlet traces `g` supported on the top face `F_+ = {x 0 = L/2}` and Neumann tests `h`
supported on the disjoint opposite bottom face `F_- = {x 0 = -L/2}` (`dist(F_+, F_-) = L > 0`) uniquely
determine ALL continuous signed coefficients `a_k = b_k` (`2 ≤ k ≤ N`) on `closedBox3 L`. -/
theorem disjointFace_poly_semilinear_simultaneous_uniqueness_3d {L M_a : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
      HasWeakH1PolyDtNClose L N a b r (VanishesOffTopFace L) (VanishesOffBotFace L) 0 →
      ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  sorry

/-- **Theorem 6 (Disjoint Opposite-Face `F_+ × F_-` `O((log log(1/δ))^{-1/5})` Stability — Track F Rung 2):**
Uniform double-logarithmic weighted `H⁻¹(Q_L)` stability (`0 < δ ≤ 1/27`) for
`(a_k - b_k) * (topFaceHarm L 0 0)^{k - 2}` against any `C¹` test `φ` vanishing on `∂Q_L`, from disjoint
single-face `F_+ × F_-` weak `H¹ ∩ C` DtN measurements. -/
theorem disjointFace_poly_semilinear_doubleLog_stability_3d {L M_a M_da : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da) {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 27 →
      ∀ (a b : ℕ → R3 → ℝ),
        (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
        (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
        (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
        ContDiff ℝ 1 (a k) → ContDiff ℝ 1 (b k) →
        (∀ x ∈ closedBox3 L, |dirDerivR b3 1 (a k) x| ≤ M_da) →
        (∀ x ∈ closedBox3 L, |dirDerivR b3 1 (b k) x| ≤ M_da) →
        (∀ x ∈ closedBox3 L, |dirDerivR b3 2 (a k) x| ≤ M_da) →
        (∀ x ∈ closedBox3 L, |dirDerivR b3 2 (b k) x| ≤ M_da) →
        (∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x) →
        HasWeakH1PolyDtNClose L N a b r (VanishesOffTopFace L) (VanishesOffBotFace L) δ →
        ∀ (φ : R3 → ℝ), ContDiff ℝ 1 φ → VanishesBoxBdryR L φ →
          |∫ x in boxSetND b3 L, ((a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2)) * φ x| ≤
            C * (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth L φ := by
  sorry

/-- **Theorem 7 (Non-Vacuity & Disjoint-Face `F_+ × F_-` Separation Witness):**
For `w(x) = cos²(π x₀) cos²(π x₁) cos²(π x₂)` on `Q_1`, `a = (w, w)` and `b = (w, 0)` satisfy every
regularity and `C¹` hypothesis, admit realizable small weak `H¹ ∩ C` solutions on disjoint opposite faces
`F_+ × F_-` with strictly unequal DtN pairings (`semilinBilin ... ≠ semilinBilin ...`), have strictly
positive weighted `H⁻¹` integral against `φ = dirSine3D 1 ![0, 0, 0]`, and satisfy the quantitative
double-logarithmic lower bound for every `0 < δ ≤ 1/27`. -/
theorem concrete_disjointFace_poly_semilinear_witness_3d :
    let w : R3 → ℝ := fun x =>
      Real.cos (Real.pi * x 0) ^ 2 * Real.cos (Real.pi * x 1) ^ 2 * Real.cos (Real.pi * x 2) ^ 2
    let a : ℕ → R3 → ℝ := fun j => if j = 2 ∨ j = 3 then w else fun _ => 0
    let b : ℕ → R3 → ℝ := fun j => if j = 2 then w else fun _ => 0
    let φ : R3 → ℝ := dirSine3D 1 ![0, 0, 0]
    (∀ j ∈ Finset.Icc 2 3, Continuous (a j)) ∧ (∀ j ∈ Finset.Icc 2 3, Continuous (b j)) ∧
    (∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |a j x| ≤ 1) ∧
    (∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |b j x| ≤ 1) ∧
    0 < |∫ x in boxSetND b3 1, ((a 3 x - b 3 x) * (topFaceHarm 1 0 0 x) ^ (3 - 2)) * φ x| ∧
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      (∃ (g h : R3 → ℝ) (u₁ u₂ : R3 → ℝ) (U₁ U₂ H : H1Ambient 1),
        ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h ∧ VanishesOffTopFace 1 g ∧ VanishesOffBotFace 1 h ∧
        IsH1Jet 1 h H ∧
        IsWeakH1PolySemilinearSol 1 3 a g u₁ U₁ ∧ (∀ x ∈ closedBox3 1, |u₁ x| ≤ r) ∧
        IsWeakH1PolySemilinearSol 1 3 b g u₂ U₂ ∧ (∀ x ∈ closedBox3 1, |u₂ x| ≤ r) ∧
        semilinBilin 1 3 a u₁ U₁ H ≠ semilinBilin 1 3 b u₂ U₂ H) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 27 →
        HasWeakH1PolyDtNClose 1 3 a b r (VanishesOffTopFace 1) (VanishesOffBotFace 1) δ →
        |∫ x in boxSetND b3 1, ((a 3 x - b 3 x) * (topFaceHarm 1 0 0 x) ^ (3 - 2)) * φ x| ≤
          C * (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth 1 φ := by
  sorry

end SemilinearEllipticCalderon3DChallenge
end
