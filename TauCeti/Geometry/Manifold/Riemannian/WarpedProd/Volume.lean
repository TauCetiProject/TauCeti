/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.LinearAlgebra.BilinearForm.DetRatio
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
@[simp]
theorem relativeVolumeDensity_warpedProdTangentSpace
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ) n w) (hw₀ : ∀ x, w x ≠ 0) (p : M × N) :
    relativeVolumeDensity (g₁.prodTangentSpace g₂) (g₁.warpedProdTangentSpace w hw hw₀ g₂) p =
      |w p.1| ^ finrank ℝ F := by
  let e := (tangentSpaceProdEquiv (I := I) (J := J) p).toLinearEquiv
  let A := (g₁.inner p.1).toBilinForm
  let B := (g₂.inner p.2).toBilinForm
  have h_congr (f : M → ℝ) :
      BilinForm.congr e (warpedProdTangentSpaceBilinear g₁.inner f g₂.inner p).toBilinForm =
        A.prod (f p.1 ^ 2 • B) := by
    rw [toBilinForm_warpedProdTangentSpaceBilinear]
    exact (BilinForm.congr e).apply_symm_apply _
  have h_prod : (g₁.prodTangentSpace g₂).inner p =
      warpedProdTangentSpaceBilinear g₁.inner (fun _ ↦ 1) g₂.inner p := by
    ext v z
    rw [prodTangentSpace_inner, warpedProdTangentSpaceBilinear_apply, one_pow, one_mul]
  have h_warp : (g₁.warpedProdTangentSpace w hw hw₀ g₂).inner p =
      warpedProdTangentSpaceBilinear g₁.inner w g₂.inner p := by
    ext v z
    rw [warpedProdTangentSpace_inner, warpedProdTangentSpaceBilinear_apply]
  have hA : A.Nondegenerate := (BilinForm.nondegenerate_iff_det_ne_zero
    (finBasis ℝ (TangentSpace I p.1))).mpr
      ((finBasis ℝ (TangentSpace I p.1)).det_bilinFormToMatrix_pos (g₁.symm p.1) (g₁.pos p.1)).ne'
  have hB : B.Nondegenerate := (BilinForm.nondegenerate_iff_det_ne_zero
    (finBasis ℝ (TangentSpace J p.2))).mpr
      ((finBasis ℝ (TangentSpace J p.2)).det_bilinFormToMatrix_pos (g₂.symm p.2) (g₂.pos p.2)).ne'
  rw [relativeVolumeDensity_def, ← BilinForm.detRatio_congr _ _ e, h_prod, h_warp,
    h_congr, h_congr, one_pow, one_smul,
    BilinForm.detRatio_prod_smul_right _ _ hA hB, TauCeti.finrank_tangentSpace,
    pow_right_comm (w p.1) 2, Real.sqrt_sq_eq_abs, abs_pow]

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
