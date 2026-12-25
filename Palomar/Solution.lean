/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.SemilinearCalderon3D
import MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
import MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D
import MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D
import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D
import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D
import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
import MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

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

section SemilinH1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]; ext x; constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]; constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V; constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma h1BoxNormSmooth_eq {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ‖MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL φ hφ‖ = h1BoxNormSmooth L φ := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1_norm_sq_eq,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValNormSq_embH1,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradNormSq_embH1,
    h1BoxNormSmooth]
  rfl

private lemma h1ValLp_coeFn' (L : ℝ)
    (u : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u : R3 → ℝ) =ᵐ[μBox3 L]
      fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
  filter_upwards [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.valProjCLM.coeFn_compLp u.1] with x hx
  exact hx

private lemma h1GradLp_coeFn' (L : ℝ)
    (u : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L u : R3 → R3) =ᵐ[μBox3 L]
      fun x => WithLp.toLp 2 (fun j : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) := by
  filter_upwards [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.coeFn_compLp u.1] with x hx
  change (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLp u.1 : R3 → R3) x = _
  rw [hx]
  ext j
  simp [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM]; rfl

private lemma semilinBilin_eq_inner {L : ℝ} {N : ℕ} {a : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    {u : R3 → ℝ} (hu : Continuous u)
    (U H : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    semilinBilin L N a u U.1 H.1 =
      ⟪MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L H⟫_ℝ +
      ⟪(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
          (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.continuous_polyNonlin ha_c hu)).toLp
          (polyNonlin N a u),
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L H⟫_ℝ := by
  let fLp := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.continuous_polyNonlin ha_c hu)).toLp
    (polyNonlin N a u)
  have h1 : ⟪MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L H⟫_ℝ =
      ∫ x, dotProduct (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        (fun j : Fin 3 => (H.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) ∂(μBox3 L) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1GradLp_coeFn' L U, h1GradLp_coeFn' L H] with x hU hH
    rw [hU, hH, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have h2 : ⟪fLp, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L H⟫_ℝ =
      ∫ x, polyNonlin N a u x * (H.1 x : EuclideanSpace ℝ (Fin 4)) 0 ∂(μBox3 L) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
      (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.continuous_polyNonlin ha_c hu)).coeFn_toLp,
      h1ValLp_coeFn' L H] with x hf hH
    rw [hf, hH, Real.inner_eq_mul, mul_comm]
  have hi1 : Integrable (fun x => dotProduct (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
      (fun j : Fin 3 => (H.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) (μBox3 L) := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U)
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L H)).congr ?_
    filter_upwards [h1GradLp_coeFn' L U, h1GradLp_coeFn' L H] with x hU hH
    rw [hU, hH, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hi2 : Integrable (fun x => polyNonlin N a u x * (H.1 x : EuclideanSpace ℝ (Fin 4)) 0) (μBox3 L) := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) fLp
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L H)).congr ?_
    filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
      (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.continuous_polyNonlin ha_c hu)).coeFn_toLp,
      h1ValLp_coeFn' L H] with x hf hH
    rw [hf, hH, Real.inner_eq_mul, mul_comm]
  rw [h1, h2, ← integral_add hi1 hi2]
  rfl

private lemma weakPolySemilinearSol_isSol {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖MathlibExt.Analysis.Scattering.SemilinearCalderon3D.weakHarmLiftCB hL g hg‖ ≤
      MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N) :
    let uC := MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm
    let u := MathlibExt.Analysis.Scattering.SemilinearCalderon3D.extBox3 hL uC
    let U := MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearSolH1 hL hMa N ha_c ha_b hg hsm
    IsWeakH1PolySemilinearSol L N a g u U.1 ∧
    (∀ x ∈ closedBox3 L, |u x| ≤ 2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N) := by
  intro uC u U
  have hu_c : Continuous u :=
    MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_extBox3 hL uC
  have hf_c : Continuous (polyNonlin N a u) :=
    MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.continuous_polyNonlin ha_c hu_c
  have hlap_c : Continuous (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g) :=
    MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_laplacianR_of_contDiff2 hg
  have hae : (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) 0) =ᵐ[μBox3 L] u := by
    have hvalU : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L U =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) +
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hlap_c)).toLp
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenC L
            (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g)) -
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hf_c)).toLp
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenC L (polyNonlin N a u)) := by
      change MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num)) +
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenH10 hL
            (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g)).1 -
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenH10 hL
            (polyNonlin N a u)).1) = _
      rw [map_sub, map_add,
        MathlibExt.Analysis.Scattering.SemilinearCalderon3D.h1ValLp_dirichletGreenH10_eq hL hlap_c,
        MathlibExt.Analysis.Scattering.SemilinearCalderon3D.h1ValLp_dirichletGreenH10_eq hL hf_c]
    have hg_ae : (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) : R3 → ℝ) =ᵐ[μBox3 L] g := by
      filter_upwards [h1ValLp_coeFn' L (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))),
        isH1Jet_embH1 hL (hg.of_le (by norm_num))] with x h1 h2
      rw [h1, h2]; rfl
    have hsub_ae := Lp.coeFn_sub
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) +
       (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hlap_c)).toLp
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenC L
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g)))
      ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hf_c)).toLp
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenC L (polyNonlin N a u)))
    have hadd_ae := Lp.coeFn_add
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))))
      ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hlap_c)).toLp
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenC L
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g)))
    filter_upwards [h1ValLp_coeFn' L U,
      (by rw [← hvalU] at hsub_ae; exact hsub_ae), hadd_ae, hg_ae,
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hlap_c)).coeFn_toLp,
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hf_c)).coeFn_toLp,
      ae_restrict_mem (MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.measurableSet_boxSetND b3 L)]
      with x hxU hxsub hxadd hxg hxlap hxf hxbox
    have hxcb : x ∈ closedBox3 L :=
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 L hxbox
    have hxu : u x = uC ⟨x, hxcb⟩ :=
      MathlibExt.Analysis.Scattering.SemilinearCalderon3D.extBox3_eq_on hL uC hxcb
    have hfp := MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearSolC_eq
      hL hMa N ha_c ha_b hg hsm ⟨x, hxcb⟩
    rw [← hxU, hxsub, Pi.sub_apply, hxadd, Pi.add_apply, hxg, hxlap, hxf, hxu, hfp]
    rfl
  refine ⟨⟨hu_c, (mem_H1Box3_iff L U.1).mpr U.2, hae, ?_, ?_⟩, ?_⟩
  · intro G hG
    rw [eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG]
    exact (mem_H10Box3_iff hL _).mpr
      ⟨(U - MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))).2,
        MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearSolH1_sub_mem
          hL hMa N ha_c ha_b hg hsm⟩
  · intro E hE
    obtain ⟨hEm, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    rw [semilinBilin_eq_inner ha_c hu_c U ⟨E, hEm⟩]
    exact MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearSolH1_weak_pde
      hL hMa N ha_c ha_b hg hsm ⟨⟨E, hEm⟩, hE0⟩
  · intro x _
    exact (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.abs_extBox3_le_norm hL uC x).trans
      (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearSolC_norm_le
        hL hMa N ha_c ha_b hg hsm)

private lemma dtn_close_to_ext {L M_a δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j)) (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    {P_D P_N : (R3 → ℝ) → Prop}
    (hclose : HasWeakH1PolyDtNClose L N a b
      (2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N)
      P_D P_N δ) :
    ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h), P_D g → P_N h →
      ∀ (hsm : ‖MathlibExt.Analysis.Scattering.SemilinearCalderon3D.weakHarmLiftCB hL g hg‖ ≤
          MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N),
      |MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearDtN
          hL hMa N ha_c ha_b hg hsm
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))) -
        MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearDtN
          hL hMa N hb_c hb_b hg hsm
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))‖ := by
  intro g h hg hh hPD hPN hsm
  have ⟨hs1, hb1⟩ := weakPolySemilinearSol_isSol hL hMa N ha_c ha_b hg hsm
  have ⟨hs2, hb2⟩ := weakPolySemilinearSol_isSol hL hMa N hb_c hb_b hg hsm
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  have hbd := hclose g h hg hh hPD hPN _ _ _ _ H.1 (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    hs1 hb1 hs2 hb2
  rw [semilinBilin_eq_inner ha_c hs1.1, semilinBilin_eq_inner hb_c hs2.1,
    ← h1BoxNormSmooth_eq hL (hh.of_le (by norm_num))] at hbd
  exact hbd

private lemma dtn_eq_to_ext {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j)) (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    {P_D P_N : (R3 → ℝ) → Prop}
    (hclose : HasWeakH1PolyDtNClose L N a b
      (2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N)
      P_D P_N 0) :
    ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h), P_D g → P_N h →
      ∀ (hsm : ‖MathlibExt.Analysis.Scattering.SemilinearCalderon3D.weakHarmLiftCB hL g hg‖ ≤
          MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N),
      MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearDtN
          hL hMa N ha_c ha_b hg hsm
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))) =
        MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearDtN
          hL hMa N hb_c hb_b hg hsm
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))) := by
  intro g h hg hh hPD hPN hsm
  have hle := dtn_close_to_ext hL hMa N ha_c hb_c ha_b hb_b hclose g h hg hh hPD hPN hsm
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

end SemilinH1Bridge

theorem poly_semilinear_calderon_simultaneous_uniqueness_3d {L M_a : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
      HasWeakH1PolyDtNClose L N a b r (fun _ => True) (fun _ => True) 0 →
      ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  refine ⟨2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius_pos hMa N),
    fun a b ha_c hb_c ha_b hb_b hdtn => ?_⟩
  exact MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.poly_semilinear_calderon_simultaneous_uniqueness_3D
    hL hMa N ha_c hb_c ha_b hb_b
    (fun g h hg hh hsm => dtn_eq_to_ext hL hMa N ha_c hb_c ha_b hb_b hdtn g h hg hh trivial trivial hsm)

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
  let D : ℝ := 8 * (k : ℝ) * ((k : ℝ) + 2) * L
  let t₀ : ℝ := 4 * (k : ℝ) * ((k : ℝ) / MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N + 1)
  let K_lin : ℝ := 4 * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
    (Real.sqrt (L ^ 3) + L ^ 3 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1))
  let C_asym : ℝ := 6144 * (k : ℝ) ^ 4 * K_lin * (1 + 1 / D) / ((D * Real.pi) ^ (3 / 2 : ℝ)) +
    2 * M_a * Real.sqrt (L ^ 3) * D
  let C_poly : ℝ := max C_asym (2 * M_a * Real.sqrt (L ^ 3) * max t₀ 1)
  have hCnn : 0 ≤ C_poly := le_trans (by
    have h1 : (0 : ℝ) ≤ max t₀ 1 := le_trans zero_le_one (le_max_right _ _)
    positivity) (le_max_right _ _)
  refine ⟨2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N,
    C_poly,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius_pos hMa N),
    hCnn, fun δ hδ hδle a b ha_c hb_c ha_b hb_b hagree hdtn φ hφ hφ_supp => ?_⟩
  have hst := MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.poly_semilinear_calderon_log_stability_3D
    hL hMa hδ hδle hk2 hkN ha_c hb_c ha_b hb_b hagree
    (fun g h hg hh hsm => dtn_close_to_ext hL hMa N ha_c hb_c ha_b hb_b hdtn g h hg hh trivial trivial hsm)
    hφ hφ_supp
  rw [h1BoxNormSmooth_eq hL (hφ.of_le (by norm_num))] at hst
  exact hst

theorem partialData_poly_semilinear_simultaneous_uniqueness_3d {L M_a : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
      HasWeakH1PolyDtNClose L N a b r (VanishesNegFace0 L) (VanishesNegFace0 L) 0 →
      ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  refine ⟨2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius_pos hMa N),
    fun a b ha_c hb_c ha_b hb_b hdtn => ?_⟩
  exact MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D.partialData_poly_semilinear_simultaneous_uniqueness_3D
    hL hMa N ha_c hb_c ha_b hb_b
    (fun g h hg hh hgf hhf hsm => dtn_eq_to_ext hL hMa N ha_c hb_c ha_b hb_b hdtn g h hg hh hgf hhf hsm)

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
  let C_pd := max 0 (MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.partialDataPolyStabConst L M_a M_da N k *
    (4 / η ^ (k - 1) + 4 * (k : ℝ) / η ^ k))
  refine ⟨2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N,
    C_pd,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius_pos hMa N),
    le_max_left _ _,
    fun δ hδ hδle a b ha_c hb_c ha_b hb_b ha_cd hb_cd ha_db hb_db hagree hdtn φ hφ hφ_supp hφ_eta => ?_⟩
  have hst := MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.partialData_poly_semilinear_interior_Hminus1_stability_3D
    hL hMa hMda hδ hδle hη hk2 hkN ha_c hb_c ha_b hb_b ha_cd hb_cd ha_db hb_db hagree
    (fun g h hg hh hgf hhf hsm => dtn_close_to_ext hL hMa N ha_c hb_c ha_b hb_b hdtn g h hg hh hgf hhf hsm)
    hφ hφ_supp hφ_eta
  rw [h1BoxNormSmooth_eq hL (hφ.of_le (by norm_num))] at hst
  have hfac_nn : 0 ≤ (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) * h1BoxNormSmooth L φ := by
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ]; linarith)
    exact mul_nonneg (Real.rpow_nonneg hlog_nn _) (Real.sqrt_nonneg _)
  calc |∫ x in boxSetND b3 L, (a k x - b k x) * φ x|
      ≤ (MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.partialDataPolyStabConst L M_a M_da N k *
          (4 / η ^ (k - 1) + 4 * (k : ℝ) / η ^ k)) *
          ((Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) * h1BoxNormSmooth L φ) := by linarith
    _ ≤ C_pd * ((Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) * h1BoxNormSmooth L φ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hfac_nn
    _ = C_pd * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) * h1BoxNormSmooth L φ := by ring

theorem disjointFace_poly_semilinear_simultaneous_uniqueness_3d {L M_a : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 2 N, Continuous (a j)) → (∀ j ∈ Finset.Icc 2 N, Continuous (b j)) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a) →
      (∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a) →
      HasWeakH1PolyDtNClose L N a b r (VanishesOffTopFace L) (VanishesOffBotFace L) 0 →
      ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  refine ⟨2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius_pos hMa N),
    fun a b ha_c hb_c ha_b hb_b hdtn => ?_⟩
  exact MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.disjointFace_poly_semilinear_simultaneous_uniqueness_3D
    hL hMa N ha_c hb_c ha_b hb_b
    (fun g h hg hh hgt hhb hsm => dtn_eq_to_ext hL hMa N ha_c hb_c ha_b hb_b hdtn g h hg hh hgt hhb hsm)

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
  let C_df := max 0 (MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.disjointFacePolyStabConst L M_a M_da N k)
  refine ⟨2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius L M_a N,
    C_df,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius_pos hMa N),
    le_max_left _ _,
    fun δ hδ hδle a b ha_c hb_c ha_b hb_b ha_cd hb_cd ha_d1 hb_d1 ha_d2 hb_d2 hagree hdtn φ hφ hφ_bdry => ?_⟩
  have hst := MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.disjointFace_poly_semilinear_doubleLog_Hminus1_stability_3D
    hL hMa hMda hδ hδle hk2 hkN ha_c hb_c ha_b hb_b ha_cd hb_cd ha_d1 hb_d1 ha_d2 hb_d2 hagree
    (fun g h hg hh hgt hhb hsm => dtn_close_to_ext hL hMa N ha_c hb_c ha_b hb_b hdtn g h hg hh hgt hhb hsm)
    hφ hφ_bdry
  rw [h1BoxNormSmooth_eq hL hφ] at hst
  have hll_nn : 0 ≤ Real.log (Real.log (1 / δ)) := by
    have h27 : (27 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 3 ≤ 27 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1]
    have hlog3 : 3 ≤ Real.log (1 / δ) := by
      simpa using Real.log_le_log (Real.exp_pos 3) (he3.trans h27)
    exact Real.log_nonneg (by linarith)
  have hfac_nn : 0 ≤ (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth L φ :=
    mul_nonneg (Real.rpow_nonneg hll_nn _) (Real.sqrt_nonneg _)
  calc |∫ x in boxSetND b3 L, ((a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2)) * φ x|
      ≤ MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.disjointFacePolyStabConst L M_a M_da N k *
          ((Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth L φ) := by linarith
    _ ≤ C_df * ((Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth L φ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hfac_nn
    _ = C_df * (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth L φ := by ring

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
  intro w a b φ
  obtain ⟨ha_c, hb_c, ha_b, hb_b, hφ, hpos, hstab⟩ :=
    MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.concrete_disjointFace_poly_semilinear_stability_witness_3D
  obtain ⟨ha_c', hb_c', ha_b', hb_b', g, h, hg, hh, hgt, hhb, hsm, hne⟩ :=
    MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D.concrete_disjointFace_poly_semilinear_witness_3D
  let r := 2 * MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius 1 1 3
  let C := max 0 (MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.disjointFacePolyStabConst 1 1 (2 * Real.pi) 3 3)
  refine ⟨ha_c, hb_c, ha_b, hb_b, hpos, r, C,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.polySemilinearRadius_pos zero_le_one 3),
    le_max_left _ _, ?_, ?_⟩
  · have ⟨hs1, hb1⟩ := weakPolySemilinearSol_isSol zero_lt_one zero_le_one 3 ha_c' ha_b' hg hsm
    have ⟨hs2, hb2⟩ := weakPolySemilinearSol_isSol zero_lt_one zero_le_one 3 hb_c' hb_b' hg hsm
    let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 1 zero_lt_one h (hh.of_le (by norm_num))
    refine ⟨g, h, _, _, _, _, H.1, hg, hh, hgt, hhb, isH1Jet_embH1 zero_lt_one (hh.of_le (by norm_num)),
      hs1, hb1, hs2, hb2, ?_⟩
    rw [semilinBilin_eq_inner ha_c' hs1.1, semilinBilin_eq_inner hb_c' hs2.1]
    exact hne
  · intro δ hδ hδle hdtn
    have hst := hstab hδ hδle
      (fun g' h' hg' hh' hgt' hhb' hsm' => dtn_close_to_ext zero_lt_one zero_le_one 3 ha_c hb_c ha_b hb_b hdtn g' h' hg' hh' hgt' hhb' hsm')
    rw [h1BoxNormSmooth_eq zero_lt_one hφ] at hst
    have hll_nn : 0 ≤ Real.log (Real.log (1 / δ)) := by
      have h27 : (27 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he3 : Real.exp 3 ≤ 27 := by
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      have hlog3 : 3 ≤ Real.log (1 / δ) := by
        simpa using Real.log_le_log (Real.exp_pos 3) (he3.trans h27)
      exact Real.log_nonneg (by linarith)
    have hfac_nn : 0 ≤ (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth 1 φ :=
      mul_nonneg (Real.rpow_nonneg hll_nn _) (Real.sqrt_nonneg _)
    calc |∫ x in boxSetND b3 1, ((a 3 x - b 3 x) * (topFaceHarm 1 0 0 x) ^ (3 - 2)) * φ x|
        ≤ MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D.disjointFacePolyStabConst 1 1 (2 * Real.pi) 3 3 *
            ((Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth 1 φ) := by
          simpa only [mul_assoc] using hst
      _ ≤ C * ((Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth 1 φ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hfac_nn
      _ = C * (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth 1 φ := by ring

end SemilinearEllipticCalderon3DChallenge
end
