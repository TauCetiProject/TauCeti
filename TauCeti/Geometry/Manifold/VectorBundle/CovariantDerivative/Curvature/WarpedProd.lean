/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.WarpedProd

/-!
# Mixed curvature of warped products

For the warped metric `g_M + f² g_N`, horizontal vectors `X, Y` and a vertical vector `V`
satisfy `R(X,V)Y = (Hess f(X,Y) / f) V`. Consequently a mixed tangent plane has sectional
curvature `-Hess f(X,X) / (f |X|²)`, independently of its nonzero vertical spanning vector.
The Hessian and the horizontal norm are those of the base metric.

These identities use the installed warped metric, characterized by
`TauCeti.Manifold.IsWarpedProduct`. The tensor identity is deduced from the one for nondegenerate
metrics of any signature.
They hold at every point, without a sign or nonvanishing assumption on the warping function:
where it vanishes the positive definite metric leaves no vertical vectors, so the divisions by it
only multiply zero.

The tensor identity allows zero vectors and zero-dimensional factors. The sectional formula
requires a nonzero vertical vector; for a zero horizontal vector both sides vanish by the
convention for division by zero.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7, Proposition 42.
-/

public section

open Bundle CovariantDerivative Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : M → ℝ}

variable [T2Space M] [T2Space N]

/-- In a warped product, `R(X,V)Y = (Hess f(X,Y) / f) V` for horizontal vectors `X, Y`
and a vertical vector `V`. The Hessian is computed on the base. -/
theorem IsWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_horizontal
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u w : TangentSpace I p.1) (v : TangentSpace J p.2) :
    tangentSpaceProdEquiv p
        ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (0, v))
          ((tangentSpaceProdEquiv p).symm (w, 0))) =
      (0, (hessian I f p.1 u w / f p.1) • v) := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · obtain rfl : v = 0 := Subsingleton.elim (α := F) v 0
    simp only [Prod.mk_zero_zero, map_zero, LinearMap.zero_apply, smul_zero]
  have hL := h.isLeviCivitaConnection_warpedProdTangentSpace hf (h.warping_ne_zero p.2)
  have hR :=
    hL.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_horizontal
      (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
      (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) (by simp) p u w v
  simpa only [gradient_ofRiemannianBundle, ofRiemannianBundle_apply,
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient] using hR

/-- The mixed metric curvature component of a warped product is minus the base Hessian
paired with the vertical metric: `⟨R(X,V)W,Y⟩ = -f Hess f(X,Y) ⟨V,W⟩_N`. -/
theorem IsWarpedProduct.inner_curvatureTensor_horizontal_vertical_vertical_horizontal
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u w : TangentSpace I p.1) (v z : TangentSpace J p.2) :
    ⟪(leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (0, v))
        ((tangentSpaceProdEquiv p).symm (0, z)),
      (tangentSpaceProdEquiv p).symm (w, 0)⟫_ℝ =
      -f p.1 * hessian I f p.1 u w * ⟪v, z⟫_ℝ := by
  -- Where the warping function vanishes there are no vertical vectors.
  rcases eq_or_ne (f p.1) 0 with hf₀ | hf₀
  · obtain rfl := h.eq_zero_of_warping_eq_zero hf₀ v
    simp only [Prod.mk_zero_zero, map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero]
  rw [(isMetricCompatible_leviCivitaConnection (I.prod J)).inner_curvatureTensor_eq_neg,
    h.inner_eq, ContinuousLinearEquiv.apply_symm_apply,
    h.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_horizontal hf p]
  simp only [inner_zero_left, zero_add, inner_smul_right]
  rw [real_inner_comm z v]
  field_simp [hf₀]

/-- A mixed plane in a warped product has sectional curvature
`-Hess f(X,X) / (f |X|²)`. The vertical vector is nonzero; no normalization is required,
and both sides vanish for a zero horizontal vector. -/
theorem IsWarpedProduct.sectionalCurvature_horizontal_vertical
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u : TangentSpace I p.1) (v : TangentSpace J p.2) (hv : v ≠ 0) :
    (leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod J)) p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (0, v)) =
      -hessian I f p.1 u u / (f p.1 * ‖u‖ ^ 2) := by
  -- A nonzero vertical vector forces the warping function not to vanish.
  have hf₀ : f p.1 ≠ 0 := fun h₀ ↦ hv (h.eq_zero_of_warping_eq_zero h₀ v)
  rcases eq_or_ne u 0 with rfl | hu
  · rw [sectionalCurvature_apply]
    simp only [Prod.mk_zero_zero, map_zero, inner_zero_right, zero_div]
    simp
  rw [sectionalCurvature_apply,
    h.inner_curvatureTensor_horizontal_vertical_vertical_horizontal hf p,
    Matrix.real_det_gram_fin_two]
  simp only [h.inner_eq, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left,
    inner_zero_right, zero_add, add_zero, mul_zero, real_inner_self_eq_norm_sq]
  field_simp [hf₀, norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]
  ring

end TauCeti.Manifold
