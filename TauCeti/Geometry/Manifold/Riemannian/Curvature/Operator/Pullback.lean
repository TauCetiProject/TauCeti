/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Isometry.ExteriorSquare
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic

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
open scoped ContDiff Manifold RealInnerProductSpace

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
    (g.pullback f hf hinj).bivectorInner x =
      (g.bivectorInner (f x)).comp (exteriorPower.map 2 (mfderiv I J f x).toLinearMap)
        (exteriorPower.map 2 (mfderiv I J f x).toLinearMap) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  let e := (mfderiv I J f x).toLinearMap.isometryOfInner fun u v ↦ by
    rw [ContinuousLinearMap.coe_coe, inner_riemannianBundle g,
      inner_riemannianBundle (g.pullback f hf hinj), pullback_inner]
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  simpa only [LinearMap.BilinForm.comp_apply, bivectorInner_apply, e,
    LinearMap.isometryOfInner_toLinearMap] using (exteriorPower.inner_map_map e a b).symm

/-- The curvature operator form of a pullback by a local diffeomorphism is transported by
the exterior square of its differential. -/
theorem curvatureOperatorForm_pullback_of_isInvertible
    (hinv : ∀ y, (mfderiv I J f y).IsInvertible) :
    (g.pullback f hf fun y ↦ (hinv y).injective).curvatureOperatorForm x =
      (g.curvatureOperatorForm (f x)).comp (exteriorPower.map 2 (mfderiv I J f x).toLinearMap)
        (exteriorPower.map 2 (mfderiv I J f x).toLinearMap) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(g.pullback f hf fun y ↦ (hinv y).injective).toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  have hiso := g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  have h := LinearMap.congr_fun₂ (g.bivectorInner_pullback hf x fun y ↦ (hinv y).injective)
    ((CovariantDerivative.leviCivitaConnection I M).curvatureEndomorphism
      (isMetricCompatible_leviCivitaConnection I) x a) b
  simpa only [LinearMap.BilinForm.comp_apply, curvatureOperatorForm_apply,
    hiso.map_curvatureEndomorphism] using h

end Bundle.ContMDiffRiemannianMetric
