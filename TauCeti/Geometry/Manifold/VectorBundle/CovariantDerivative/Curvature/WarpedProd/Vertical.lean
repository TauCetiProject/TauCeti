/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.WarpedProd

/-!
# Vertical curvature of warped products

For the warped metric `g_M + f² g_N`, the curvature on three vertical vectors is vertical:

`R(U,V)W = R_N(U,V)W - |grad f|² (⟪V,W⟫_N U - ⟪U,W⟫_N V)`.

Consequently a vertical two-plane has sectional curvature
`(K_N - |grad f|²) / f²`. The vectors on the right are measured in the original fibre metric,
not its rescaling by `f²`. These formulas supply the vertical components needed when tracing
warped-product curvature. No completeness or curvature assumption on either factor is needed.
The tensor formula includes dependent and zero vectors; the sectional formula requires an
independent pair. The warping function is not assumed nonzero: where it vanishes there are no
vertical vectors. The tensor formula is deduced from the one for nondegenerate metrics of any
signature.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7, Proposition 42.
  We use `R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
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

/-- On three vertical vectors, warped-product curvature is the fibre curvature minus the
constant-curvature tensor with coefficient `|grad f|²`, and has no horizontal component.
All inner products on the right use the original metric of `N`. -/
theorem IsWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_vertical
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u v w : TangentSpace J p.2) :
    tangentSpaceProdEquiv (I := I) (J := J) p
      ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
        ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, u))
        ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, v))
        ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, w))) =
      (0, (leviCivitaConnection J N).curvatureTensor p.2 u v w -
        ‖mgradient I f p.1‖ ^ 2 • (inner ℝ v w • u - inner ℝ u w • v)) := by
  obtain ⟨_, _, _, _, _, hf', hL⟩ := h.exists_isLeviCivitaConnection_warpedProdTangentSpace p
  rcases hf' hf.continuous with hF | rfl
  · -- Over a fibre of dimension zero there are no vertical vectors.
    obtain rfl : u = 0 := Subsingleton.elim (α := F) u 0
    obtain rfl : v = 0 := Subsingleton.elim (α := F) v 0
    simp only [Prod.mk_zero_zero, map_zero, LinearMap.zero_apply, smul_zero, sub_self]
  have hR := hL.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_vertical
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) (by simp) p u v w
  simpa only [gradient_ofRiemannianBundle, ofRiemannianBundle_apply,
    real_inner_self_eq_norm_sq] using hR

/-- A vertical two-plane in `g_M + f² g_N` has sectional curvature
`(K_N - |grad f|²) / f²`. The spanning vectors and `K_N` on the right use the unscaled
fibre metric. Independence is essential: the totalized sectional quotient is zero on
dependent pairs, whereas the displayed correction need not be. -/
theorem IsWarpedProduct.sectionalCurvature_vertical
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (p : M × N) (u v : TangentSpace J p.2)
    (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod J)) p
        ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, u))
        ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, v)) =
      ((leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) p.2 u v - ‖mgradient I f p.1‖ ^ 2) /
          f p.1 ^ 2 := by
  have hf₀ : f p.1 ≠ 0 := fun h0 ↦ by
    have := huv.ne_zero 0
    exact this (by simpa using h.eq_zero_of_warping_eq_zero h0 u)
  let e := tangentSpaceProdEquiv (I := I) (J := J) p
  have hi (a b : TangentSpace J p.2) :
      inner ℝ (e.symm (0, a)) (e.symm (0, b)) = f p.1 ^ 2 * inner ℝ a b := by
    rw [h.inner_eq]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add]
  have hgram : (Matrix.gram ℝ ![e.symm (0, u), e.symm (0, v)]).det =
      f p.1 ^ 4 * (Matrix.gram ℝ ![u, v]).det := by
    simp only [Matrix.real_det_gram_fin_two, hi]
    ring
  have hD := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv
  rw [sectionalCurvature_apply, sectionalCurvature_apply, hgram,
    h.inner_eq, h.tangentSpaceProdEquiv_curvatureTensor_vertical hf p]
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add,
    inner_sub_left, real_inner_smul_left]
  have hdet : inner ℝ v v * inner ℝ u u - inner ℝ u v * inner ℝ v u =
      (Matrix.gram ℝ ![u, v]).det := by
    rw [Matrix.real_det_gram_fin_two, real_inner_comm v u]
    ring
  rw [hdet]
  field_simp [hf₀, hD]

end TauCeti.Manifold
