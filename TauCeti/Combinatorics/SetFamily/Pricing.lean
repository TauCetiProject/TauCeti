/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.FractionalCover
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Preorder.Finite

/-!
# Tight covers from element prices

A nonnegative pricing is feasible if the sum of the prices in each set is at most its cost.
A set is tight when this bound is an equality. For nonnegative costs there is a feasible
pricing whose tight sets cover every element in the family. If every element belongs to at
most `f` sets, the resulting cover costs at most `f` times the cost of any fractional cover.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, §1.5,
  Theorem 1.9, p. 24 (the pricing method of Bar-Yehuda and Even).
-/

open Finset

namespace TauCeti

variable {ι α : Type*} {S : ι → Finset α} {c : ι → ℝ}

private theorem exists_pricing_with_tight_set [Finite ι] {y : α → ℝ} {e : α}
    (he : ∃ i, e ∈ S i) (hy : ∀ i, ∑ a ∈ S i, y a ≤ c i) :
    ∃ z : α → ℝ, y ≤ z ∧ (∀ i, ∑ a ∈ S i, z a ≤ c i) ∧
      {i | (∑ a ∈ S i, y a) = c i} ⊆ {i | (∑ a ∈ S i, z a) = c i} ∧
      ∃ i, e ∈ S i ∧ (∑ a ∈ S i, z a) = c i := by
  classical
  let slack (i : ι) : ℝ := c i - ∑ a ∈ S i, y a
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image {i | e ∈ S i} slack (Set.toFinite _) he
  have hej : e ∈ S j := hj
  have hδ : 0 ≤ slack j := sub_nonneg.mpr (hy j)
  let z (a : α) : ℝ := y a + if a = e then slack j else 0
  have hle : y ≤ z := fun a ↦ le_add_of_nonneg_right (by split <;> simp [hδ])
  have hsum (i : ι) : ∑ a ∈ S i, z a = (∑ a ∈ S i, y a) + if e ∈ S i then slack j else 0 := by
    simp [z, sum_add_distrib]
  refine ⟨z, hle, ?_, ?_, ⟨j, hej, ?_⟩⟩
  · intro i
    by_cases hi : e ∈ S i
    · simpa only [hsum, ite_eq_left hi] using add_le_of_le_sub_left (hmin i hi)
    · simpa [hsum, hi] using hy i
  · intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    by_cases hei : e ∈ S i
    · -- If an incident set is already tight, the minimum slack is zero.
      have hz : slack j = 0 := (le_antisymm · hδ) (by simpa [slack, hi] using hmin i hei)
      simp [hsum, hei, hz, hi]
    · simp [hsum, hei, hi]
  · simp [hsum, hej, slack]

public section

/-- For nonnegative set costs there are nonnegative prices on the elements such that each
set costs at least the sum of its prices and every element in the family lies in a set where
equality holds. -/
theorem exists_pricing_tight_cover [Finite ι] (hc : ∀ i, 0 ≤ c i) :
    ∃ y : α → ℝ, (∀ a, 0 ≤ y a) ∧ (∀ i, ∑ a ∈ S i, y a ≤ c i) ∧
      ∀ j, ∀ e ∈ S j, ∃ i, e ∈ S i ∧ (∑ a ∈ S i, y a) = c i := by
  let feasible : Set (α → ℝ) := {y | (∀ a, 0 ≤ y a) ∧ ∀ i, ∑ a ∈ S i, y a ≤ c i}
  let tight (y : α → ℝ) : Set ι := {i | (∑ a ∈ S i, y a) = c i}
  have hzero : (fun _ ↦ 0) ∈ feasible := ⟨fun _ ↦ le_rfl, by simpa using hc⟩
  -- A maximal family of tight sets exists because the index type is finite.
  obtain ⟨y, ⟨hy₀, hy⟩, hmax⟩ :=
    Set.Finite.exists_maximalFor' tight feasible (Set.toFinite _) ⟨_, hzero⟩
  refine ⟨y, hy₀, hy, fun j e he ↦ ?_⟩
  by_contra hnone
  obtain ⟨z, hyz, hz, hsub, i, hei, hti⟩ := exists_pricing_with_tight_set ⟨j, he⟩ hy
  have hzmem : z ∈ feasible := ⟨fun a ↦ (hy₀ a).trans (hyz a), hz⟩
  have hback : tight z ⊆ tight y := hmax hzmem hsub
  exact hnone ⟨i, hei, hback hti⟩

/-- If set costs are nonnegative and each element belongs to at most `f` sets, there is a
cover whose cost is at most `f` times the cost of every fractional cover. Taking the indicator
of an ordinary cover gives the same comparison with its cost. -/
theorem exists_cover_finsum_cost_le_mul [Fintype ι] [DecidableEq α] (hc : ∀ i, 0 ≤ c i)
    {f : ℕ} (hf : ∀ e, #{i | e ∈ S i} ≤ f) :
    ∃ J : Set ι, (∀ j, ∀ e ∈ S j, ∃ i ∈ J, e ∈ S i) ∧
      ∀ x, IsFractionalCover S x → ∑ᶠ i ∈ J, c i ≤ f * ∑ i, c i * x i := by
  obtain ⟨y, hy₀, hy, hcover⟩ := exists_pricing_tight_cover hc (S := S)
  refine ⟨{i | (∑ a ∈ S i, y a) = c i}, ?_, fun x hx ↦ ?_⟩
  · intro j e he
    obtain ⟨i, hei, hti⟩ := hcover j e he
    exact ⟨i, hti, hei⟩
  · exact hx.finsum_tight_cost_le_mul
      (fun e ↦ (card_le_card (monotone_filter_right _ fun _ _ hi ↦ hi.2)).trans (hf e))
      (fun e _ ↦ hy₀ e) hy

end

end TauCeti
