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
images of sets that eventually carry the moving probability measures. Such sets are nonempty and
meet every positive-measure set eventually. The resulting `Metric.infDist` limit is therefore an
actual approximation, rather than the convention `Metric.infDist x ∅ = 0`. The moving source
supports provide such sets when they carry their measures, as they do on hereditarily Lindelöf
spaces, including compact metric spaces.

## Main results

* `MeasureTheory.ProbabilityMeasure.tendsto_infDist_image_of_tendsto`: a point of the weak limit's
  support is approximated by images of sets that eventually carry the moving measures, with no
  topology required on the source spaces.
* `MeasureTheory.ProbabilityMeasure.tendsto_infDist_image_support_of_tendsto`: the approximation
  by images of the moving source supports when those supports carry the measures.
-/

public section

open Filter MeasureTheory Set Topology Metric

namespace MeasureTheory.ProbabilityMeasure

/-- If sets `K i` eventually carry probability measures `μs` whose pushforwards along `f`
converge weakly to `P`, then every point `w` of the support of `P` is approximated by points of
`f i '' K i`. The carrying sets are nonempty, since they carry probability measures, so
`Metric.infDist` measures an actual approximation rather than the empty-set convention
`Metric.infDist x ∅ = 0`. -/
theorem tendsto_infDist_image_of_tendsto {ι : Type*} {Ω : ι → Type*} {Θ : Type*}
    [∀ i, MeasurableSpace (Ω i)] [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {l : Filter ι} {μs : ∀ i, ProbabilityMeasure (Ω i)}
    {f : ∀ i, Ω i → Θ} {P : ProbabilityMeasure Θ}
    {K : ∀ i, Set (Ω i)} (hK : ∀ᶠ i in l, K i ∈ ae (μs i : Measure (Ω i)))
    (hf : ∀ i, AEMeasurable (f i) (μs i))
    (h : Tendsto (fun i ↦ (μs i).map (f i)) l (𝓝 P)) {w : Θ}
    (hw : w ∈ (P : Measure Θ).support) :
    Tendsto (fun i ↦ infDist w (f i '' K i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_0_eq_abs, abs_of_nonneg infDist_nonneg]
  intro ε hε
  -- Portmanteau makes the ball have positive mass eventually. Pull it back and meet the set.
  have hpos : ∀ᶠ i in l, 0 < ((μs i).map (f i) : Measure Θ) (ball w ε) :=
    ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support h hw
      (ball_mem_nhds w hε)
  filter_upwards [hpos, hK] with i hi hKi
  rw [ProbabilityMeasure.map_apply' (μs i) (hf i) isOpen_ball.measurableSet] at hi
  obtain ⟨z, hzs, hz⟩ := Filter.frequently_iff.mp (frequently_ae_mem_iff.2 hi.ne') hKi
  have him : f i z ∈ f i '' K i := mem_image_of_mem (f i) hzs
  exact (infDist_le_dist_of_mem him).trans_lt (mem_ball'.mp (mem_preimage.mp hz))

/-- The case of the supports, which carry the measures on hereditarily Lindelöf spaces. -/
theorem tendsto_infDist_image_support_of_tendsto {ι : Type*} {Ω : ι → Type*} {Θ : Type*}
    [∀ i, TopologicalSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {l : Filter ι} {μs : ∀ i, ProbabilityMeasure (Ω i)}
    {f : ∀ i, Ω i → Θ} {P : ProbabilityMeasure Θ}
    (hμs : ∀ i, (μs i : Measure (Ω i)).support ∈ ae (μs i : Measure (Ω i)))
    (hf : ∀ i, AEMeasurable (f i) (μs i))
    (h : Tendsto (fun i ↦ (μs i).map (f i)) l (𝓝 P)) {w : Θ}
    (hw : w ∈ (P : Measure Θ).support) :
    Tendsto (fun i ↦ infDist w (f i '' (μs i : Measure (Ω i)).support)) l (𝓝 0) :=
  tendsto_infDist_image_of_tendsto (Filter.Eventually.of_forall hμs) hf h hw

end MeasureTheory.ProbabilityMeasure
