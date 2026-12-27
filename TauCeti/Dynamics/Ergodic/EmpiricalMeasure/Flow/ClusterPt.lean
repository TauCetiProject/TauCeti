/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.Bochner.Support

/-!
# Cluster points from limits of time averages

Suppose the time averages of each continuous function with compact support converge
to its integral. Each point of the support of the limit measure is a cluster point
of the path at infinity. Indeed, if a tail misses a neighborhood of that point,
a test function supported there has a positive integral but its averages tend to zero.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- If the interval averages converge to the integrals along a filter of times
tending to infinity, the path visits each neighborhood of a point in the support
of the limit measure at arbitrarily large times. -/
theorem mapClusterPt_of_tendsto_intervalAverage
    {X : Type*} [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop) {q : ℝ → X}
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun T : ℝ ↦ ⨍ t in (0 : ℝ)..T, f (q t)) l (𝓝 (∫ y, f y ∂μ)))
    {y : X} (hy : y ∈ μ.support) : MapClusterPt y atTop q := by
  rw [mapClusterPt_atTop_iff_forall_mem_closure]
  intro s
  by_contra hs
  obtain ⟨f, hf, hz, hk, hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := y)) isClosed_closure (disjoint_singleton_left.mpr hs)
  have hp : 0 < ∫ y, f y ∂μ := by
    refine integral_pos_of_mem_support_map measurable_id IsClosedMap.id f.continuous
      (f.continuous.integrable_of_hasCompactSupport hk)
      (Eventually.of_forall fun z ↦ (hb z).1) (a := y) ?_ ?_
    · rwa [Measure.map_id]
    · intro z hz'
      rw [id_eq] at hz'
      rw [hz', hf (mem_singleton y)]
      exact zero_lt_one
  have ht : Tendsto (fun T : ℝ ↦ ⨍ t in (0 : ℝ)..T, f (q t)) atTop (𝓝 0) := by
    let c := ∫ t in Ioc (0 : ℝ) s, f (q t)
    have hc : Tendsto (fun T : ℝ ↦ c / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (0 : ℝ)] with T hsT hT
    rw [interval_average_eq_div, sub_zero, intervalIntegral.integral_of_le hT]
    refine congrArg (· / T) (Eq.symm ?_)
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc le_rfl hsT) ?_
    rintro t ⟨ht, hts⟩
    have hst : s < t := lt_of_not_ge fun h ↦ hts ⟨ht.1, h⟩
    exact hz (subset_closure (mem_image_of_mem _ hst.le))
  exact hp.ne' (tendsto_nhds_unique (h f f.continuous hk) (ht.mono_left hl))

end TauCeti
