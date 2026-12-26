/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Curvature operators of Riemannian products

The curvature form of a product is the sum of the factor curvature forms pulled back along
the exterior squares of the tangent projections. In particular, products preserve
nonnegative curvature operator, including on bivectors that are not decomposable.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace K N] [IsManifold J ∞ N]
  (g₁ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (g₂ : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))

/-- The curvature form of the product pulls the two factor forms back along the tangent
projections on exterior squares. -/
theorem curvatureOperatorForm_prodTangentSpace (p : M × N) :
    let e := (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).toLinearEquiv.toLinearMap
    let f₁ := exteriorPower.map 2 ((LinearMap.fst ℝ _ _).comp e)
    let f₂ := exteriorPower.map 2 ((LinearMap.snd ℝ _ _).comp e)
    (g₁.prodTangentSpace g₂).curvatureOperatorForm p =
      (g₁.curvatureOperatorForm p.1).comp f₁ f₁ + (g₂.curvatureOperatorForm p.2).comp f₂ f₂ := by
  dsimp only
  -- The two forms are linear in each argument, so it suffices to compare generating wedges.
  refine exteriorPower.linearMap_ext_ιMulti_two fun u v ↦
    exteriorPower.linearMap_ext_ιMulti_two fun w z ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.BilinForm.comp_apply,
    exteriorPower.map_apply_ιMulti, curvatureOperatorForm_ιMulti, Function.comp_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact riemannCurvatureTensor_prodTangentSpace g₁ g₂ p u v z w

/-- A product of metrics with nonnegative curvature operator has nonnegative curvature
operator. -/
theorem hasNonnegativeCurvatureOperatorAt_prodTangentSpace {p : M × N}
    (h₁ : g₁.HasNonnegativeCurvatureOperatorAt p.1)
    (h₂ : g₂.HasNonnegativeCurvatureOperatorAt p.2) :
    (g₁.prodTangentSpace g₂).HasNonnegativeCurvatureOperatorAt p := by
  rw [hasNonnegativeCurvatureOperatorAt_iff_curvatureOperatorForm] at h₁ h₂ ⊢
  intro z
  rw [curvatureOperatorForm_prodTangentSpace]
  simp only [LinearMap.add_apply, LinearMap.BilinForm.comp_apply]
  exact add_nonneg (h₁ _) (h₂ _)

/-- Taking the product with the standard real line preserves nonnegative curvature operator. -/
theorem hasNonnegativeCurvatureOperatorAt_cylinder {p : M × ℝ}
    (h : g₁.HasNonnegativeCurvatureOperatorAt p.1) :
    g₁.cylinder.HasNonnegativeCurvatureOperatorAt p := by
  rw [cylinder_eq_prodTangentSpace]
  apply hasNonnegativeCurvatureOperatorAt_prodTangentSpace _ _ h
  exact hasNonnegativeCurvatureOperatorAt_of_isConstantCurvatureTensor
    (isConstantCurvatureTensor_riemannianMetricVectorSpace_ofLE (F := ℝ) le_top) le_rfl p.2

end Bundle.ContMDiffRiemannianMetric
