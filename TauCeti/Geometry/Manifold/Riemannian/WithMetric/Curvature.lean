/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# Curvature norm of a metric copy

The tautological isometry identifies the full curvature norm on the copy with that of the
supplied metric.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.WithMetric

/-- The full curvature norm on the metric copy equals that of the supplied metric. -/
@[simp]
theorem riemannCurvatureNorm_toWithMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (x : M) :
    (CovariantDerivative.leviCivitaConnection I (WithMetric g)).riemannCurvatureNorm
        (toWithMetric g x) = g.riemannCurvatureNorm x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simpa only [coe_riemannianIsometry, ofWithMetric_toWithMetric,
    ContMDiffRiemannianMetric.riemannCurvatureNorm_def] using
    ((riemannianIsometry g).isLocalRiemannianIsometry.riemannCurvatureNorm_map
      (toWithMetric g x)).symm

end TauCeti.WithMetric
