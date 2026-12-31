/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.TangentialTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# Continuity of the tangential Ricci trace

The continuous Ricci diagonal on the ambient tangent bundle gives continuity of the tangential
Ricci trace of a continuously differentiable immersion.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {f : M → N}

namespace Bundle.ContMDiffRiemannianMetric

/-- The tangential Ricci trace of a continuously differentiable immersion is continuous. -/
theorem continuous_metricTracePullback_ricciTensor
    (hf : ContMDiff I J 1 f) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (g : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) :
    Continuous (g.toRiemannianMetric.metricTracePullback f hinj g.ricciTensor) :=
  g.continuous_metricTracePullback hf hinj (by
    let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle J ∞ F (TangentSpace J : N → Type _) :=
      ⟨g.inner, g.contMDiff, g.inner_eq⟩
    simpa only [g.ricciTensor_def] using
      (CovariantDerivative.leviCivitaConnection
        J N).continuous_ricciTensor_apply_self_tangentBundle)

end Bundle.ContMDiffRiemannianMetric
