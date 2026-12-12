/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Pullback of curvature operator pairings

Pullback along a local diffeomorphism transports the metric and curvature pairings by
the exterior square of the differential.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace K N]
  [T2Space N] [IsManifold J ∞ N]
  (g : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
  {f : M → N} (hf : ContMDiff I J (∞ + 1) f)
  (x : M)

omit [T2Space M] [T2Space N] in
/-- The bivector metric of a pullback is obtained by applying the exterior-square differential
to both arguments of the target bivector metric. -/
theorem bivectorInner_pullback (hinj : ∀ y, Function.Injective (mfderiv I J f y)) :
    let df := exteriorPower.map 2 (mfderiv I J f x).toLinearMap
    (g.pullback f hf hinj).bivectorInner x =
      (g.bivectorInner (f x)).comp df df := by
  refine exteriorPower.linearMap_ext_ιMulti_two fun u v ↦
    exteriorPower.linearMap_ext_ιMulti_two fun w z ↦ ?_
  simp only [LinearMap.BilinForm.comp_apply, exteriorPower.map_apply_ιMulti_two,
    ContinuousLinearMap.coe_coe, bivectorInner_ιMulti_two, pullback_inner]

/-- The curvature operator form of a pullback by a local diffeomorphism is transported by
the exterior square of its differential. -/
theorem curvatureOperatorForm_pullback_of_isInvertible
    (hinv : ∀ y, (mfderiv I J f y).IsInvertible) :
    let df := exteriorPower.map 2 (mfderiv I J f x).toLinearMap
    (g.pullback f hf fun y ↦ (hinv y).injective).curvatureOperatorForm x =
      (g.curvatureOperatorForm (f x)).comp df df := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(g.pullback f hf fun y ↦ (hinv y).injective).toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  refine exteriorPower.linearMap_ext_ιMulti_two fun u v ↦
    exteriorPower.linearMap_ext_ιMulti_two fun w z ↦ ?_
  simp only [LinearMap.BilinForm.comp_apply, exteriorPower.map_apply_ιMulti_two,
    ContinuousLinearMap.coe_coe, curvatureOperatorForm_ιMulti, Matrix.cons_val_zero,
    Matrix.cons_val_one, riemannCurvatureTensor_apply]
  have hiso := g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv
  exact (hiso.inner_curvatureTensor_mfderiv x u v z w).symm

end Bundle.ContMDiffRiemannianMetric
