/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.MeasureTheory.Integral.Bochner.Support

/-!
# Cluster points from limits of time averages

Suppose the time averages of each continuous function with compact support converge
to its integral. Each point of the support of the limit measure is a cluster point
of the path at infinity. If a tail misses a neighborhood of that point, a test
function with positive integral vanishes along the tail. Its time integral is
`o(T)`, so its averages tend to zero.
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
    have ho : (fun t : ℝ ↦ f (q t)) =o[atTop] fun t : ℝ ↦ t ^ (0 : ℝ) := by
      refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop s] with t ht
      exact (hz (subset_closure (mem_image_of_mem _ ht))).symm
    simpa only [interval_average_eq_div, sub_zero, zero_add, Real.rpow_one] using
      (ho.intervalIntegral_rpow (a := 0) (by norm_num)).tendsto_div_nhds_zero
  exact hp.ne' (tendsto_nhds_unique (h f f.continuous hk) (ht.mono_left hl))

end TauCeti
