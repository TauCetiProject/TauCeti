/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.Riemannian.WarpedProd.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.WarpedProd

/-!
# Horizontal curvature of a warped product

For the warped metric `g_M + f² g_N`, horizontal vectors have exactly the curvature of the
base: `R((u, 0), (v, 0)) (w, 0) = (R_M(u, v) w, 0)`. Consequently a horizontal plane has the
same sectional curvature as the corresponding plane in the base. These identities supply
the horizontal terms in curvature contractions of warped products.

The tangent-product equivalence identifies horizontal vectors without introducing another
tangent-space carrier. The tensor identity is deduced from the one for nondegenerate metrics of any
signature. No smoothness or nonvanishing assumption on `f` is needed: a smooth warped metric has a
smooth nowhere vanishing warping function
(`TauCeti.Manifold.IsWarpedProduct.exists_contMDiff_ne_zero`). The sectional formula also holds
on dependent pairs, since both sides use the same totalized Gram-determinant quotient.

The curvature convention is `R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z`.

## Main results

* `TauCeti.Manifold.IsWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_horizontal`:
  horizontal curvature agrees with base curvature.
* `TauCeti.Manifold.IsWarpedProduct.sectionalCurvature_horizontal`:
  horizontal sectional curvature agrees with base sectional curvature.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7, Proposition 42.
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
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : M → ℝ}

variable [T2Space M] [T2Space N]

/-- Horizontal curvature of a warped product is the horizontal lift of the base curvature.
This tensor identity holds for arbitrary vectors, including zero and dependent triples. -/
theorem IsWarpedProduct.tangentSpaceProdEquiv_curvatureTensor_horizontal
    (h : IsWarpedProduct I J N f) (hf : MDifferentiable I 𝓘(ℝ) f)
    (p : M × N) (u v w : TangentSpace I p.1) :
    tangentSpaceProdEquiv p
      ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (v, 0))
        ((tangentSpaceProdEquiv p).symm (w, 0))) =
      ((leviCivitaConnection I M).curvatureTensor p.1 u v w, 0) := by
  obtain ⟨f', hf', hf'₀, h'⟩ := h.exists_contMDiff_ne_zero hf.continuous p.2
  have := h'.isContMDiffRiemannianBundle_fibre (n := ∞) (hf'₀ p.1)
  exact (h'.isLeviCivitaConnection_warpedProdTangentSpace hf'
    hf'₀).tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal
      (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
      (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) (by simp) p u v w

/-- The sectional curvature of a horizontal plane in a warped product is its base sectional
curvature. On dependent pairs both totalized quotients are zero, so no independence guard is
needed for this equality. -/
theorem IsWarpedProduct.sectionalCurvature_horizontal
    (h : IsWarpedProduct I J N f) (hf : MDifferentiable I 𝓘(ℝ) f)
    (p : M × N) (u v : TangentSpace I p.1) :
    (leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (I.prod J) (M := M × N)) p
      ((tangentSpaceProdEquiv p).symm (u, 0))
      ((tangentSpaceProdEquiv p).symm (v, 0)) =
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I (M := M)) p.1 u v := by
  simp only [sectionalCurvature_apply, Matrix.real_det_gram_fin_two]
  simp only [h.inner_eq, h.tangentSpaceProdEquiv_curvatureTensor_horizontal hf,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, mul_zero, add_zero]

end TauCeti.Manifold
