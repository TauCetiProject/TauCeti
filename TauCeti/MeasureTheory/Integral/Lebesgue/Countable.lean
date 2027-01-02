/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Lebesgue integrals at single points and limits on countable spaces

When singletons are measurable, each point `x` of a set contributes at least `f x * μ {x}` to
the lower integral over the set, even if the function or set is nonmeasurable.

On a countable space with measurable singletons, pointwise convergence to a function that
eventually bounds the approximants from above gives convergence of their lower integrals.
The limiting integral may be infinite, which allows the criterion to handle limits involving
extended moments of discrete distributions.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-- When singletons are measurable, the lower integral over a set is at least the contribution of
any point of the set. Neither the function nor the set needs to be measurable. -/
theorem MeasureTheory.mul_measure_singleton_le_setLIntegral {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} (f : α → ℝ≥0∞) {s : Set α} {x : α} (hx : x ∈ s) :
    f x * μ {x} ≤ ∫⁻ y in s, f y ∂μ :=
  (lintegral_singleton f x).symm.trans_le (lintegral_mono_set (Set.singleton_subset_iff.2 hx))

namespace TauCeti

/-- On a countable space with measurable singletons, pointwise convergence to an eventual
pointwise upper bound implies convergence of the lower integrals, including an infinite limit. -/
theorem tendsto_lintegral_countable_of_eventually_le {α ι : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {ν : Measure α}
    {l : Filter ι} {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞}
    (hle : ∀ᶠ i in l, ∀ k, f i k ≤ g k)
    (ht : ∀ k, Tendsto (fun i ↦ f i k) l (𝓝 (g k))) :
    Tendsto (fun i ↦ ∫⁻ k, f i k ∂ν) l (𝓝 (∫⁻ k, g k ∂ν)) := by
  simp only [lintegral_countable']
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [tsum_eq_iSup_sum, lt_iSup_iff] at ha
    obtain ⟨s, hs⟩ := ha
    have hlim : Tendsto (fun i ↦ ∑ k ∈ s, f i k * ν {k}) l
        (𝓝 (∑ k ∈ s, g k * ν {k})) := by
      refine tendsto_finsetSum s fun k _ ↦ ?_
      by_cases hg : g k = 0
      · rw [hg, zero_mul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hle] with i hi
        have hf : f i k = 0 := nonpos_iff_eq_zero.mp (hg ▸ hi k)
        rw [hf, zero_mul]
      · exact ENNReal.Tendsto.mul_const (ht k) (Or.inl hg)
    filter_upwards [hlim.eventually (lt_mem_nhds hs)] with i hi
    exact hi.trans_le (sum_le_tsum s)
  · filter_upwards [hle] with i hi
    exact lt_of_le_of_lt (tsum_le_tsum fun k ↦ by gcongr; exact hi k) hb

end TauCeti
