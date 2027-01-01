/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Proportions, points of positive mass and finite unions in outer measure

The proportion `μ (s ∩ t) / μ t` of a set `s` in a set `t` is at most one, and a countable set of
positive mass contains a point of positive mass. A union of `n` sets of mass at most `c / n` has
mass at most `c`. These are stated for `OuterMeasureClass`, which
covers both outer measures and measures without requiring a measurable space.

## Main results

* `MeasureTheory.measure_inter_div_le_one`
* `MeasureTheory.exists_mem_measure_singleton_ne_zero`
* `MeasureTheory.measure_biUnion_finset_le_of_forall_le_div_card`
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α F : Type*} [FunLike F (Set α) ℝ≥0∞] [OuterMeasureClass F α] {μ : F}

/-- The proportion `μ (s ∩ t) / μ t` of a set `s` in a set `t` is at most one. -/
theorem measure_inter_div_le_one (s t : Set α) : μ (s ∩ t) / μ t ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)

/-- A countable set of positive mass contains a point of positive mass. -/
theorem exists_mem_measure_singleton_ne_zero {s : Set α} (hs : s.Countable) (h : μ s ≠ 0) :
    ∃ x ∈ s, μ {x} ≠ 0 := by
  by_contra! h'
  exact h ((measure_null_iff_singleton hs).2 h')

/-- Removing the null singletons from a finite carrier leaves a carrier of positive-mass
points. -/
theorem exists_finset_subset_measure_compl_eq_zero {t : Finset α} (ht : μ (↑t)ᶜ = 0) :
    ∃ s : Finset α, s ⊆ t ∧ μ (↑s)ᶜ = 0 ∧ ∀ x ∈ s, μ {x} ≠ 0 := by
  classical
  refine ⟨t.filter fun ζ ↦ μ {ζ} ≠ 0, Finset.filter_subset _ _, ?_,
    fun ζ hζ ↦ (Finset.mem_filter.1 hζ).2⟩
  refine measure_mono_null (t := (↑t)ᶜ ∪ ⋃ ζ ∈ t.filter fun ζ ↦ μ {ζ} = 0, {ζ}) (fun z hz ↦ ?_)
    (measure_union_null ht ((measure_biUnion_null_iff (Finset.countable_toSet _)).2
      fun ζ hζ ↦ (Finset.mem_filter.1 hζ).2))
  by_cases hzt : z ∈ t <;> simp_all

/-- If each of the sets `B i`, for `i` in a finite set `t`, has mass at most `c / #t`, then their
union has mass at most `c`. For empty `t` the union is empty. -/
theorem measure_biUnion_finset_le_of_forall_le_div_card {ι : Type*} {t : Finset ι} {B : ι → Set α}
    {c : ℝ≥0∞} (h : ∀ i ∈ t, μ (B i) ≤ c / t.card) : μ (⋃ i ∈ t, B i) ≤ c :=
  calc μ (⋃ i ∈ t, B i) ≤ ∑ i ∈ t, μ (B i) := measure_biUnion_finset_le t B
    _ ≤ t.card • (c / t.card) := Finset.sum_le_card_nsmul t _ _ h
    _ = t.card * (c / t.card) := nsmul_eq_mul _ _
    _ ≤ c := ENNReal.mul_div_le

end MeasureTheory
