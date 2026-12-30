/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.WarpedProd

/-!
# Scalar curvature of warped products

For the metric `g_M + f² g_N`, with `n = dim N`, scalar curvature is

`Scal_M + Scal_N / f² - 2n Δf / f - n(n-1)|grad f|² / f²`.

Here `Δ` is the native Laplace–Beltrami operator `div grad`, and the fibre scalar
curvature and gradient use the original factor metrics. The formula is deduced from
the one for nondegenerate metrics of any signature. It includes zero-dimensional factors
and needs no nonvanishing or positivity hypothesis on `f`: the warped inner product is
positive definite, so `f` vanishes nowhere unless the fibre has dimension zero.

## Main results

* `TauCeti.Manifold.IsWarpedProduct.scalarCurvature`: the formula for an installed warped metric.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_warpedProdTangentSpace`: the formula for the
  warped-product construction on smooth metrics.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7,
  Proposition 42 and Corollary 43 (warped-product curvature and its contractions).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : M → ℝ} (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
  (p : M × N)

include h hf

/-- Scalar curvature of `g_M + f² g_N`, with `Δ = div grad` on the base and the
original fibre scalar curvature. The dimension coefficients are real, so the formula
also includes zero-dimensional fibres. -/
theorem IsWarpedProduct.scalarCurvature :
    (leviCivitaConnection (I.prod J) (M × N)).scalarCurvature p =
      (leviCivitaConnection I M).scalarCurvature p.1 +
        (leviCivitaConnection J N).scalarCurvature p.2 / f p.1 ^ 2 -
        2 * (Module.finrank ℝ F : ℝ) * laplaceBeltrami I f p.1 / f p.1 -
        (Module.finrank ℝ F : ℝ) * (Module.finrank ℝ F - 1) *
          ‖mgradient I f p.1‖ ^ 2 / f p.1 ^ 2 := by
  obtain ⟨f', hf's, hf'₀, _, _, hf', hL⟩ :=
    h.exists_isLeviCivitaConnection_warpedProdTangentSpace p
  -- At `p`, the warped product of the nondegenerate metrics is the inner product.
  have hg (v w : TangentSpace (I.prod J) p) :
      (ofRiemannianBundle I M).warpedProdTangentSpace f' hf's hf'₀ (ofRiemannianBundle J N) p v w =
        inner ℝ v w := by
    rw [warpedProdTangentSpace_apply, ofRiemannianBundle_apply, ofRiemannianBundle_apply,
      h.inner_eq]
    rcases hf' hf.continuous with hF | rfl
    · have hv : (tangentSpaceProdEquiv p v).2 = 0 := Subsingleton.elim (α := F) _ _
      rw [hv, inner_zero_left, mul_zero, mul_zero]
    · rfl
  have hS := hL.scalarCurvature_warpedProdTangentSpace
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) (by simp) p
  rw [scalarCurvature_eq_of_apply_eq_inner _ _ hg] at hS
  simp only [gradient_ofRiemannianBundle, scalarCurvature_ofRiemannianBundle,
    ofRiemannianBundle_apply, real_inner_self_eq_norm_sq, ← divergence_def,
    ← laplaceBeltrami_def] at hS
  rw [hS]
  rcases hf' hf.continuous with hF | rfl
  · -- Over a fibre of dimension zero the warping function does not matter.
    have hN : (leviCivitaConnection J N).scalarCurvature p.2 = 0 :=
      scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ _ <| by
        ext u v w
        exact Subsingleton.elim (α := F) _ _
    rw [hN, Module.finrank_zero_of_subsingleton]
    simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero]
  · rfl

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- Scalar curvature of the warped product constructed from two smooth metrics.
The Laplacian and gradient are taken with respect to the base metric `g₁`, with
`Δ = div grad`. No positivity assumption on the nowhere-zero warping function is needed. -/
theorem scalarCurvature_warpedProdTangentSpace
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) (p : M × N) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).scalarCurvature p =
      g₁.scalarCurvature p.1 + g₂.scalarCurvature p.2 / f p.1 ^ 2 -
        2 * (Module.finrank ℝ F : ℝ) * laplaceBeltrami I f p.1 / f p.1 -
        (Module.finrank ℝ F : ℝ) * (Module.finrank ℝ F - 1) *
          ‖mgradient I f p.1‖ ^ 2 / f p.1 ^ 2 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) :=
    ⟨(g₁.warpedProdTangentSpace f hf hf₀ g₂).toRiemannianMetric⟩
  have h : TauCeti.Manifold.IsWarpedProduct I J N f :=
    TauCeti.Manifold.isWarpedProduct_of_eq hf₀ (warpedProdTangentSpace_toRiemannianMetric ..)
  rw [scalarCurvature_def, scalarCurvature_def, scalarCurvature_def]
  exact h.scalarCurvature hf p

end Bundle.ContMDiffRiemannianMetric
