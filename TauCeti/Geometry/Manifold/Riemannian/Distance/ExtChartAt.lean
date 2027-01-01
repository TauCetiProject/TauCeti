/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.LocalContraction
import TauCeti.Topology.VectorBundle.Riemannian.Existence

/-!
# Metrics on a manifold that are locally comparable to the charts

The Riemannian distance of a continuous Riemannian metric is comparable, near each point `x`, to the
distance measured in the extended chart at `x`. Consequently every finite-dimensional `C¹`
manifold that is Hausdorff and paracompact carries a metric inducing its topology with this
property.
Local estimates in charts can therefore be stated with one distance on the whole manifold, without
choosing a Riemannian metric.

## Main results

* `TauCeti.exists_eventually_bilipschitz_riemannianEDist_extChartAt`: the truncated Riemannian
  distance and the distance in the extended chart at `x` bound each other near `x`.
* `TauCeti.exists_metricSpace_bilipschitz_extChartAt`: existence, in finite dimension, of a metric
  that is comparable to all extended charts near their base points.
-/

public section

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Near a point `x` of a Riemannian manifold, the Riemannian distance truncated at `1` and the
distance in the extended chart at `x` are comparable. -/
theorem exists_eventually_bilipschitz_riemannianEDist_extChartAt {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [RegularSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x)] (x : X) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ y : X × X in 𝓝 (x, x),
      ‖extChartAt I x y.1 - extChartAt I x y.2‖ ≤
          L * (min (Manifold.riemannianEDist I y.1 y.2) 1).toReal ∧
        (min (Manifold.riemannianEDist I y.1 y.2) 1).toReal ≤
          L * ‖extChartAt I x y.1 - extChartAt I x y.2‖ := by
  let _ : PseudoEMetricSpace X := .ofRiemannianMetric I X
  have hdist (a b : X) : Manifold.riemannianEDist I a b = edist a b :=
    (IsRiemannianManifold.out a b).symm
  obtain ⟨U, hxU, -, -, r, -, e, he, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    Manifold.exists_bilipschitz_chart_ball_inter_range (I := I) (x := x) univ_mem
  have h2 : ∀ᶠ y : X × X in 𝓝 (x, x), edist y.1 y.2 < 1 := by
    have : Tendsto (fun y : X × X ↦ edist y.1 y.2) (𝓝 (x, x)) (𝓝 0) := by
      simpa using (continuous_fst.edist continuous_snd).tendsto (x, x)
    exact this.eventually_lt_const one_pos
  have hU := U.isOpen.mem_nhds hxU
  refine ⟨C + D + 1, by positivity, ?_⟩
  filter_upwards [h2, prod_mem_nhds hU hU] with y hy ⟨ha, hb⟩
  rw [hdist, min_eq_left hy.le]
  have e1 := hC ⟨y.1, ha⟩ ⟨y.2, hb⟩
  rw [Subtype.edist_eq, he, he, Subtype.edist_eq] at e1
  have e2 := hD (e ⟨y.1, ha⟩) (e ⟨y.2, hb⟩)
  rw [e.symm_apply_apply, e.symm_apply_apply, Subtype.edist_eq, Subtype.edist_eq, he, he] at e2
  replace e1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hy.ne_top) e1
  replace e2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) e2
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm] at e1 e2
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · gcongr; linarith [D.coe_nonneg]
  · gcongr; linarith [C.coe_nonneg]

/-- A finite-dimensional Hausdorff paracompact `C¹` manifold has a metric, inducing its topology,
that is comparable near each point `x` to the distance in the extended chart at `x`. -/
theorem exists_metricSpace_bilipschitz_extChartAt [FiniteDimensional ℝ E]
    (I : ModelWithCorners ℝ E H) (X : Type*) [t : TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] [T2Space X] [ParacompactSpace X] :
    ∃ d : MetricSpace X, d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
      ∀ x : X, ∃ L : ℝ, 0 < L ∧ ∀ᶠ y : X × X in 𝓝 (x, x),
        ‖extChartAt I x y.1 - extChartAt I x y.2‖ ≤ L * d.dist y.1 y.2 ∧
          d.dist y.1 y.2 ≤ L * ‖extChartAt I x y.1 - extChartAt I x y.2‖ := by
  obtain ⟨g⟩ := nonempty_continuousRiemannianMetric (F := E) (E := fun x : X ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : X ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g
  refine ⟨MetricSpace.ofTruncatedRiemannianMetric I X, rfl, fun x ↦ ?_⟩
  obtain ⟨L, hL, h⟩ := exists_eventually_bilipschitz_riemannianEDist_extChartAt (I := I) x
  refine ⟨L, hL, h.mono fun y hy ↦ ?_⟩
  rw [MetricSpace.ofTruncatedRiemannianMetric_dist I y.1 y.2]
  exact hy

end TauCeti
