/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Support

/-!
# Support approximation under weak convergence of probability measures

Weakly convergent pushforwards approximate every point of the limit support by images of the
moving source supports, provided each source support carries its measure. This condition makes
positive-measure sets meet the support and makes the support of a nonzero probability measure
nonempty. The resulting `Metric.infDist` bound is therefore an actual approximation, rather than
the convention `Metric.infDist x ∅ = 0`. Hereditarily Lindelöf spaces, including compact metric
spaces, satisfy the support condition automatically.

## Main results

* `MeasureTheory.ProbabilityMeasure.tendsto_infDist_image_support_of_tendsto`: a point of the
  limit support is approximated by images of the moving source supports.
-/

public section

open Filter MeasureTheory Set Topology Metric

namespace MeasureTheory.ProbabilityMeasure

/-- If the pushforwards of probability measures `μs` along `f` converge weakly to the pushforward
of `ν` along `g`, then every point `g y` with `y` in the support of `ν` is approximated by points
of `f i '' (μs i).support`. The maps need only be ae measurable; the limit map is continuous at
`y` so that `g y` belongs to the pushforward support. Each moving source support is assumed
conull, so positive-measure sets meet it and it is nonempty; thus `Metric.infDist` describes
actual approximation rather than the empty-set convention. -/
theorem tendsto_infDist_image_support_of_tendsto {ι : Type*} {Ω : ι → Type*} {Ω' Θ : Type*}
    [∀ i, TopologicalSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [TopologicalSpace Ω'] [MeasurableSpace Ω'] [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {l : Filter ι} {μs : ∀ i, ProbabilityMeasure (Ω i)}
    {ν : ProbabilityMeasure Ω'} {f : ∀ i, Ω i → Θ} {g : Ω' → Θ}
    (hμs : ∀ i, (μs i : Measure (Ω i)).support ∈ ae (μs i : Measure (Ω i)))
    (hf : ∀ i, AEMeasurable (f i) (μs i)) (hg : AEMeasurable g ν)
    (h : Tendsto (fun i ↦ (μs i).map (f i)) l (𝓝 (ν.map g))) {y : Ω'}
    (hgy : ContinuousAt g y) (hy : y ∈ (ν : Measure Ω').support) :
    Tendsto (fun i ↦ infDist (g y) (f i '' (μs i : Measure (Ω i)).support)) l (𝓝 0) := by
  -- First put the image of `y` in the support of the limiting pushforward.
  have hw : g y ∈ ((ν.map g : ProbabilityMeasure Θ) : Measure Θ).support := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      Measure.mem_support_map_of_continuousAt hg hgy hy
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg infDist_nonneg]
  intro ε hε
  -- Portmanteau makes the ball have positive mass eventually. Pull it back and meet the support.
  have hpos : ∀ᶠ i in l, 0 < ((μs i).map (f i) : Measure Θ) (ball (g y) ε) :=
    ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support h hw
      (ball_mem_nhds _ hε)
  filter_upwards [hpos] with i hi
  rw [ProbabilityMeasure.map_apply' (μs i) (hf i) isOpen_ball.measurableSet] at hi
  obtain ⟨z, hz, hzs⟩ := ((frequently_ae_mem_iff.2 hi.ne').and_eventually
    (eventually_mem_set.2 (hμs i))).exists
  have him : f i z ∈ f i '' (μs i : Measure (Ω i)).support := mem_image_of_mem (f i) hzs
  exact (infDist_le_dist_of_mem him).trans_lt (mem_ball'.mp (mem_preimage.mp hz))

end MeasureTheory.ProbabilityMeasure
