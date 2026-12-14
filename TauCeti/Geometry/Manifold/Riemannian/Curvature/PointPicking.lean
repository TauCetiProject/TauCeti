/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Topology.MetricSpace.PointPicking.Basic

/-!
# Scalar-curvature point picking

A compact intrinsic search ball admits a smaller ball with scalar curvature
controlled by its value at the selected center.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 9.62.
* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Manifold Set TauCeti TauCeti.Manifold TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M]

/-- A compact intrinsic closed ball centered at a point of positive scalar curvature contains
a center of at least that curvature. A smaller ball about the new center stays in the original
open ball, has scalar curvature at most four times the selected value, and has radius at least
half the original radius after measuring each radius in its own scalar-curvature scale. -/
theorem exists_scalarCurvature_pointPicking
    [PreconnectedSpace M] (m : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (x : M) {r : ℝ} (hr : 0 < r) (hx : 0 < m.scalarCurvature x)
    (hcompact : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric m)
      IsCompact (Metric.closedBall (toWithMetric m x) r)) :
    ∃ (q : M) (ρ : ℝ),
      riemannianEDist I (toWithMetric m q) (toWithMetric m x) < ENNReal.ofReal r ∧
      m.scalarCurvature x ≤ m.scalarCurvature q ∧
      0 < ρ ∧ r * Real.sqrt (m.scalarCurvature x) / 2 ≤
        ρ * Real.sqrt (m.scalarCurvature q) ∧
      ∀ y : M,
        riemannianEDist I (toWithMetric m y) (toWithMetric m q) < ENNReal.ofReal ρ →
        riemannianEDist I (toWithMetric m y) (toWithMetric m x) < ENNReal.ofReal r ∧
        m.scalarCurvature y ≤ 4 * m.scalarCurvature q := by
  let := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric m)
  let z := toWithMetric m x
  let f : WithMetric m → ℝ := fun y ↦ Real.sqrt (m.scalarCurvature y.ofWithMetric)
  have hf : Continuous f :=
    (m.continuous_scalarCurvature.comp continuous_ofWithMetric).sqrt
  have hz : 0 < f z := Real.sqrt_pos.mpr hx
  have hweight : 0 < pointPickingWeight z r f z := by
    rw [pointPickingWeight_self]
    exact mul_pos hr hz
  obtain ⟨q, _, hq, hqpos, _, hqweight, ρ, hρ, _, hsub, _, hscale, hbound⟩ :=
    hcompact.exists_mem_ball_isMaxOn_pointPickingWeight Subset.rfl hf.continuousOn
      (Metric.mem_closedBall_self hr.le) hweight
  have hfzq : f z ≤ f q := by
    rw [pointPickingWeight_self, pointPickingWeight_apply] at hqweight
    exact le_of_mul_le_mul_left (hqweight.trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ dist_nonneg) hqpos.le)) hr
  have hscal : m.scalarCurvature x ≤ m.scalarCurvature q.ofWithMetric :=
    (Real.sqrt_le_sqrt_iff (Real.sqrt_pos.mp hqpos).le).mp hfzq
  have hmem (u v : WithMetric m) (a : ℝ) :
      riemannianEDist I u v < ENNReal.ofReal a ↔ u ∈ Metric.ball v a := by
    rw [← IsRiemannianManifold.out (I := I), ← Metric.mem_eball, Metric.eball_ofReal]
  refine ⟨q.ofWithMetric, ρ, (hmem _ _ _).mpr (by simpa only [toWithMetric_ofWithMetric] using hq),
    hscal, hρ, ?_, ?_⟩
  · simpa only [pointPickingWeight_self] using hscale
  · intro y hy
    rw [toWithMetric_ofWithMetric] at hy
    have hyρ := (hmem _ _ _).mp hy
    have hyr := hsub hyρ
    have hyf := hbound (toWithMetric m y)
      (Metric.ball_subset_closedBall hyr) hyρ
    refine ⟨(hmem _ _ _).mpr hyr, ?_⟩
    have hsq := (Real.sqrt_le_iff.mp hyf).2
    simp only [f] at hsq
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_pos.mp hqpos).le] at hsq
    nlinarith only [hsq]

end Bundle.ContMDiffRiemannianMetric
