/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd

/-!
# Curvature of semi-Riemannian product metrics

Let `g₁` and `g₂` be nondegenerate metrics of any signature on `M` and `N`, and give `M × N` the
orthogonal product metric `g₁ + g₂`. For Levi-Civita connections `D₁`, `D₂` and `cov` of the three
metrics, the curvature tensor is the product of those of the factors, and the Ricci tensor and the
scalar curvature are the sums of those of the factors:

`R((u₁, u₂), (v₁, v₂)) (w₁, w₂) = (R₁(u₁, v₁) w₁, R₂(u₂, v₂) w₂)`,
`Ric((u₁, u₂), (v₁, v₂)) = Ric₁(u₁, v₁) + Ric₂(u₂, v₂)`, and `S(x, y) = S₁(x) + S₂(y)`.

The three connections are assumed smooth (`ContMDiffCovariantDerivative _ ∞`), and the regularity
class `k` in which the metrics are bundled must satisfy `2 ≤ k`: the statements do not cover metrics
whose Levi-Civita connections have finite regularity.

These are the formulas for warped products with warping function `1`. The Riemannian case is
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection`:

* `tangentSpaceProdEquiv_curvatureTensor_prodTangentSpace`: the curvature tensor.
* `ricciTensor_prodTangentSpace`: the Ricci tensor.
* `scalarCurvature_prodTangentSpace`: the scalar curvature.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Proposition 42 and Corollary 43, with warping function `1`.
-/

public section

noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] {k : ℕ∞ω}
  {g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k}
  {D₁ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {D₂ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {cov : CovariantDerivative (I.prod J) (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)}
  [ContMDiffCovariantDerivative D₁ ∞] [ContMDiffCovariantDerivative D₂ ∞]
  [ContMDiffCovariantDerivative cov ∞]

omit [T2Space M] [ContMDiffCovariantDerivative D₁ ∞] in
/-- The gradient of the constant warping function `1` is parallel. -/
private theorem cov_gradient_one (x : M) : D₁ (g₁.gradient fun _ ↦ (1 : ℝ)) x = 0 := by
  rw [funext (g₁.gradient_const 1)]
  exact D₁.isCovariantDerivativeOnUniv.zero

/-- **The curvature tensor of a semi-Riemannian product metric** is the product of the curvature
tensors of the factors: `R((u₁, u₂), (v₁, v₂)) (w₁, w₂) = (R₁(u₁, v₁) w₁, R₂(u₂, v₂) w₂)`. -/
theorem tangentSpaceProdEquiv_curvatureTensor_prodTangentSpace
    (h : (g₁.prodTangentSpace g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u v w : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p (cov.curvatureTensor p u v w) =
      (D₁.curvatureTensor p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p w).1,
        D₂.curvatureTensor p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p w).2) := by
  rw [prodTangentSpace_eq_warpedProdTangentSpace] at h
  rw [h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace h₁ h₂ hk]
  simp only [cov_gradient_one, gradient_const, map_zero, zero_apply, smul_zero, zero_smul,
    sub_zero, add_zero, zero_div]

/-- **The Ricci tensor of a semi-Riemannian product metric** is the sum of the Ricci tensors of the
factors: `Ric((u₁, u₂), (v₁, v₂)) = Ric₁(u₁, v₁) + Ric₂(u₂, v₂)`. -/
theorem ricciTensor_prodTangentSpace
    (h : (g₁.prodTangentSpace g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u v : TangentSpace (I.prod J) p) :
    cov.ricciTensor p u v =
      D₁.ricciTensor p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
        D₂.ricciTensor p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [prodTangentSpace_eq_warpedProdTangentSpace] at h
  rw [h.ricciTensor_warpedProdTangentSpace h₁ h₂ hk]
  simp only [cov_gradient_one, gradient_const, ContinuousLinearMap.toLinearMap_zero, map_zero,
    zero_apply, mul_zero, zero_mul, sub_zero, add_zero]

/-- **The scalar curvature of a semi-Riemannian product metric** is the sum of the scalar
curvatures of the factors: `S(x, y) = S₁(x) + S₂(y)`. -/
theorem scalarCurvature_prodTangentSpace
    (h : (g₁.prodTangentSpace g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) :
    (g₁.prodTangentSpace g₂).scalarCurvature cov p =
      g₁.scalarCurvature D₁ p.1 + g₂.scalarCurvature D₂ p.2 := by
  rw [prodTangentSpace_eq_warpedProdTangentSpace] at h ⊢
  rw [h.scalarCurvature_warpedProdTangentSpace h₁ h₂ hk]
  simp only [cov_gradient_one, gradient_const, ContinuousLinearMap.toLinearMap_zero, map_zero,
    mul_zero, sub_zero, one_pow, div_one]

end TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection
