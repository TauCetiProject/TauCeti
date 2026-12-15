/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Support approximation under weak convergence of probability measures

Weakly convergent pushforwards approximate every point of the support of their weak limit by
images of the moving source supports, provided each source support carries its measure. This
condition makes positive-measure sets meet the support and makes the support of a nonzero
probability measure nonempty. The resulting `Metric.infDist` limit is therefore an actual
approximation, rather than the convention `Metric.infDist x ∅ = 0`. Hereditarily Lindelöf spaces,
including compact metric spaces, satisfy the support condition automatically.

## Main results

* `MeasureTheory.ProbabilityMeasure.tendsto_infDist_image_support_of_tendsto`: a point of the
  weak limit's support is approximated by images of the moving source supports.
-/

public section

open Filter MeasureTheory Set Topology Metric

namespace MeasureTheory.ProbabilityMeasure

/-- If the pushforwards of probability measures `μs` along `f` converge weakly to `P`, then every
point `w` of the support of the weak limit `P` is approximated by points of
`f i '' (μs i).support`. Each moving source support is assumed conull, so positive-measure sets
meet it and it is nonempty; thus `Metric.infDist` describes actual approximation rather than the
empty-set convention. -/
theorem tendsto_infDist_image_support_of_tendsto {ι : Type*} {Ω : ι → Type*} {Θ : Type*}
    [∀ i, TopologicalSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {l : Filter ι} {μs : ∀ i, ProbabilityMeasure (Ω i)}
    {f : ∀ i, Ω i → Θ} {P : ProbabilityMeasure Θ}
    (hμs : ∀ i, (μs i : Measure (Ω i)).support ∈ ae (μs i : Measure (Ω i)))
    (hf : ∀ i, AEMeasurable (f i) (μs i))
    (h : Tendsto (fun i ↦ (μs i).map (f i)) l (𝓝 P)) {w : Θ}
    (hw : w ∈ (P : Measure Θ).support) :
    Tendsto (fun i ↦ infDist w (f i '' (μs i : Measure (Ω i)).support)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_0_eq_abs, abs_of_nonneg infDist_nonneg]
  intro ε hε
  -- Portmanteau makes the ball have positive mass eventually. Pull it back and meet the support.
  have hpos : ∀ᶠ i in l, 0 < ((μs i).map (f i) : Measure Θ) (ball w ε) :=
    ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support h hw
      (ball_mem_nhds w hε)
  filter_upwards [hpos] with i hi
  rw [ProbabilityMeasure.map_apply' (μs i) (hf i) isOpen_ball.measurableSet] at hi
  obtain ⟨z, hzs, hz⟩ := Filter.frequently_iff.mp (frequently_ae_mem_iff.2 hi.ne') (hμs i)
  have him : f i z ∈ f i '' (μs i : Measure (Ω i)).support := mem_image_of_mem (f i) hzs
  exact (infDist_le_dist_of_mem him).trans_lt (mem_ball'.mp (mem_preimage.mp hz))

end MeasureTheory.ProbabilityMeasure
