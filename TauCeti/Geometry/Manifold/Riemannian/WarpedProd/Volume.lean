/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The relative volume density of a warped product

Warping the second metric multiplies the product volume density by the
absolute value of the warping function raised to the dimension of the
second factor. This gives the radial power in the volume of a cone.
-/

public noncomputable section

open Bundle MeasureTheory Module TauCeti TauCeti.Manifold
open scoped ContDiff Manifold TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] {n : ℕ∞ω}

open LinearMap in
/-- The relative volume density of the warped metric with respect to the product
metric is the absolute warping factor to the power of the fibre dimension. -/
theorem relativeVolumeDensity_warpedProdTangentSpace
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ) n w) (hw₀ : ∀ x, w x ≠ 0) (p : M × N) :
    relativeVolumeDensity (g₁.prodTangentSpace g₂) (g₁.warpedProdTangentSpace w hw hw₀ g₂) p =
      |w p.1| ^ finrank ℝ F := by
  let e := (tangentSpaceProdEquiv (I := I) (J := J) p).toLinearEquiv
  have h_e (v : TangentSpace I p.1 × TangentSpace J p.2) :
      tangentSpaceProdEquiv p (e.symm v) = v := e.apply_symm_apply v
  let A := (g₁.inner p.1).toBilinForm
  let B := (g₂.inner p.2).toBilinForm
  have h_prod : BilinForm.congr e ((g₁.prodTangentSpace g₂).inner p).toBilinForm = A.prod B := by
    refine LinearMap.ext₂ fun v z ↦ ?_
    rw [BilinForm.congr_apply, ContinuousLinearMap.toBilinForm_apply, prodTangentSpace_inner]
    simp only [h_e, A, B, BilinForm.prod_apply, ContinuousLinearMap.toBilinForm_apply]
  have h_warp : BilinForm.congr e
      ((g₁.warpedProdTangentSpace w hw hw₀ g₂).inner p).toBilinForm =
      A.prod (w p.1 ^ 2 • B) := by
    refine LinearMap.ext₂ fun v z ↦ ?_
    rw [BilinForm.congr_apply, ContinuousLinearMap.toBilinForm_apply, warpedProdTangentSpace_inner]
    simp only [h_e, A, B, BilinForm.prod_apply, ContinuousLinearMap.toBilinForm_apply,
      LinearMap.smul_apply, smul_eq_mul]
  let a := finBasis ℝ (TangentSpace I p.1)
  let b := finBasis ℝ (TangentSpace J p.2)
  have ha : (A.toMatrix a).det ≠ 0 :=
    (a.det_bilinFormToMatrix_pos (g₁.symm p.1) (g₁.pos p.1)).ne'
  have hb : (B.toMatrix b).det ≠ 0 :=
    (b.det_bilinFormToMatrix_pos (g₂.symm p.2) (g₂.pos p.2)).ne'
  rw [relativeVolumeDensity_def, ← BilinForm.detRatio_congr _ _ e, h_prod, h_warp,
    (a.prod b).bilinFormDetRatio_eq, BilinForm.toMatrix_prod, BilinForm.toMatrix_prod,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, map_smul, Matrix.det_smul,
    Fintype.card_fin]
  have h_det : (A.toMatrix a).det * (B.toMatrix b).det ≠ 0 := mul_ne_zero ha hb
  rw [mul_left_comm,
    mul_div_cancel_right₀ _ h_det, TauCeti.finrank_tangentSpace, ← pow_mul, mul_comm 2, pow_mul,
    Real.sqrt_sq_eq_abs, abs_pow]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

/-- Riemannian volume of the warped product is the product of the factor volumes
weighted by the absolute warping function to the dimension of the second factor. -/
theorem riemannianVolume_warpedProdTangentSpace
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ) n w) (hw₀ : ∀ x, w x ≠ 0) :
    letI g := g₁.warpedProdTangentSpace w hw hw₀ g₂
    letI : RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g₁.toContinuousRiemannianMetric
    letI : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
      instIsContinuousRiemannianBundle g₂.toContinuousRiemannianMetric
    riemannianVolume (I.prod J) (M × N) =
      ((riemannianVolume I M).prod (riemannianVolume J N)).withDensity
        fun p ↦ ENNReal.ofReal (|w p.1| ^ finrank ℝ F) := by
  have h := riemannianVolume_eq_withDensity_relativeVolumeDensity (g₁.prodTangentSpace g₂)
    (g₁.warpedProdTangentSpace w hw hw₀ g₂)
  simp_rw [relativeVolumeDensity_warpedProdTangentSpace] at h
  rw [h]
  congr 1
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g₁.toContinuousRiemannianMetric
  let : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    instIsContinuousRiemannianBundle g₂.toContinuousRiemannianMetric
  have h_bundle :
      (⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩ :
        RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)) =
      instRiemannianBundleProd := by
    apply congrArg RiemannianBundle.mk
    rw [riemannianBundleProd_g, prodTangentSpace_toRiemannianMetric]
    rfl
  convert riemannianVolume_prod (I := I) (J := J) (M := M) (N := N) using 1
  congr 1
  exact proof_irrel_heq _ _

end Bundle.ContMDiffRiemannianMetric
