/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Horizontal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Vertical
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.WarpedProd

/-!
# Ricci curvature of warped products

For the metric `g_M + f² g_N`, the Ricci tensor has horizontal block
`Ric_M - (dim N / f) Hess f`, zero mixed block, and vertical block
`Ric_N - (f Δf + (dim N - 1) |grad f|²) g_N`.
Here `Δ = div grad`, and all quantities on the right use the original factor metrics.
These contractions turn the horizontal, mixed and vertical curvature formulas into
criteria for Ricci curvature of warped metrics. The formulas allow zero-dimensional
factors. All block formulas and the full formula hold without a nonvanishing hypothesis on the
warping function: at a point where it vanishes, the warped inner product is degenerate on the
vertical vectors, so a vertical tangent vector of the (positive definite) product metric is zero.
The full formula is deduced from the one for nondegenerate metrics of any signature, and the block
formulas are its special cases.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7, Corollary 43.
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
  {f : M → ℝ}

/-- The full Ricci transformation law for a warped metric, on arbitrary tangent vectors.
The horizontal and vertical entries are read using the canonical tangent-product equivalence. -/
theorem IsWarpedProduct.ricciTensor_eq
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u v : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p u v =
      (leviCivitaConnection I M).ricciTensor p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 -
        (Module.finrank ℝ F : ℝ) / f p.1 *
          hessian I f p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
      (leviCivitaConnection J N).ricciTensor p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 -
        (f p.1 * laplaceBeltrami I f p.1 +
          ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f p.1‖ ^ 2) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  have key {f' : M → ℝ} (h' : IsWarpedProduct I J N f') (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
      (hf'₀ : ∀ x, f' x ≠ 0) :=
    (h'.isLeviCivitaConnection_warpedProdTangentSpace hf' hf'₀).ricciTensor_warpedProdTangentSpace
      (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
      (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) (by simp) p u v
  simp only [gradient_ofRiemannianBundle, ofRiemannianBundle_apply, real_inner_self_eq_norm_sq,
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient, ← divergence_def,
    ← laplaceBeltrami_def] at key
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- Over a fibre of dimension zero the warping function does not matter.
    have hu : (tangentSpaceProdEquiv p u).2 = 0 := Subsingleton.elim (α := F) _ _
    rw [key (h.of_subsingleton fun _ ↦ 1) contMDiff_const fun _ ↦ one_ne_zero, hu,
      Module.finrank_zero_of_subsingleton]
    simp only [Nat.cast_zero, zero_div, zero_mul, inner_zero_left, mul_zero]
  · exact key h hf (h.warping_ne_zero p.2)

/-- The horizontal Ricci tensor of `g_M + f² g_N` is
`Ric_M - (dim N / f) Hess f`, evaluated on unscaled base vectors. -/
theorem IsWarpedProduct.ricciTensor_horizontal
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u v : TangentSpace I p.1) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (v, 0)) =
      (leviCivitaConnection I M).ricciTensor p.1 u v -
        (Module.finrank ℝ F : ℝ) / f p.1 * hessian I f p.1 u v := by
  rw [h.ricciTensor_eq hf]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero,
    inner_zero_left, mul_zero, add_zero, sub_zero]

/-- The Ricci tensor of a warped product has zero horizontal-vertical block. -/
-- Use this as a rewrite lemma in named tangent-product coordinates; `simp` expands the equivalence.
theorem IsWarpedProduct.ricciTensor_horizontal_vertical
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u : TangentSpace I p.1) (v : TangentSpace J p.2) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (0, v)) = 0 := by
  rw [h.ricciTensor_eq hf]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply,
    hessian_zero_right, inner_zero_left, mul_zero, add_zero, sub_zero]

/-- The vertical Ricci tensor of `g_M + f² g_N`, expressed in the original fibre metric.
The Laplace–Beltrami operator on the right has sign `Δ = div grad`. -/
theorem IsWarpedProduct.ricciTensor_vertical
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u v : TangentSpace J p.2) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, u))
        ((tangentSpaceProdEquiv p).symm (0, v)) =
      (leviCivitaConnection J N).ricciTensor p.2 u v -
        (f p.1 * laplaceBeltrami I f p.1 +
          ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f p.1‖ ^ 2) * inner ℝ u v := by
  rw [h.ricciTensor_eq hf]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero,
    hessian_zero_left, mul_zero, zero_add, sub_zero]

/-- The vertical-horizontal Ricci block vanishes as well. -/
theorem IsWarpedProduct.ricciTensor_vertical_horizontal
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u : TangentSpace J p.2) (v : TangentSpace I p.1) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, u))
        ((tangentSpaceProdEquiv p).symm (v, 0)) = 0 := by
  rw [h.ricciTensor_eq hf]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply,
    hessian_zero_left, inner_zero_right, mul_zero, add_zero, sub_zero]

end TauCeti.Manifold
