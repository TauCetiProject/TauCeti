/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Positive

/-!
# Scalar bounds from nonnegative Ricci curvature

The trace of the Ricci tensor bounds its quadratic form when Ricci curvature is nonnegative.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Nonnegative Ricci curvature at a point implies nonnegative scalar curvature and bounds
each Ricci quadratic value by the scalar curvature times the squared length of the vector. -/
theorem ricci_bounds_of_ricci_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M)
    (hnonneg :
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      ∀ v, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    0 ≤ g.scalarCurvature x ∧
      ∀ v : TangentSpace I x,
        (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) ≤
        g.scalarCurvature x * g.inner x v v := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let cov := CovariantDerivative.leviCivitaConnection I M
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) := cov.ricciTensor x
  have htr : LinearMap.BilinMap.metricTrace B = g.scalarCurvature x := by
    rw [g.scalarCurvature_def, CovariantDerivative.scalarCurvature_apply]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [← htr]
    exact LinearMap.BilinMap.metricTrace_nonneg hnonneg
  · rw [← g.norm_sq x v, ← htr]
    exact LinearMap.BilinMap.apply_self_le_metricTrace_mul_norm_sq hnonneg v

end Bundle.ContMDiffRiemannianMetric
