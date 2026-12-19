/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the elements of a finite set of naturals above a threshold

For a finite set `A` of natural numbers, the number `#{x ∈ A | t ≤ x}` of its elements that are at
least `t` is antitone in `t`, drops by at most `t' - t` from `t` to `t' ≥ t`, and drops from `x`
to `x + 1` exactly when `x ∈ A`. In particular these counts determine `A`.

## Main results

* `Finset.card_filter_le_le_card_filter_le_add`: at most `t' - t` elements of `A` lie in `[t, t')`.
* `Finset.lt_card_and_le_sup_of_lt_card_filter_le`: a count above `m` at the threshold `t` gives
  `m < #A` and `t ≤ A.sup id`.
* `Finset.card_filter_le_succ_lt_iff`: the count drops from `x` to `x + 1` exactly when `x ∈ A`.
* `Finset.eq_of_forall_card_filter_le_eq`: the counts determine the set.

## References

These counting lemmas come from the construction of a self-conjugate Young diagram from its
arms, adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), file
`COMB/Partitions/SelfConjugate.lean`.
-/

public section

namespace Finset

/-- The number of elements of `A` that are at least `t` is antitone in `t`. -/
theorem antitone_card_filter_le {α : Type*} [Preorder α] [DecidableLE α] (A : Finset α) :
    Antitone fun t ↦ #{x ∈ A | t ≤ x} :=
  fun _ _ h ↦ card_le_card (monotone_filter_right _ fun _ _ hx ↦ h.trans hx)

/-- At most `t' - t` elements of `A` lie in `[t, t')`. -/
theorem card_filter_le_le_card_filter_le_add (A : Finset ℕ) (t t' : ℕ) :
    #{x ∈ A | t ≤ x} ≤ #{x ∈ A | t' ≤ x} + (t' - t) := by
  have hsub : {x ∈ A | t ≤ x} ⊆ {x ∈ A | t' ≤ x} ∪ Ico t t' := fun x hx ↦ by
    simp only [mem_filter, mem_union, mem_Ico] at hx ⊢
    rcases le_or_gt t' x with h' | h'
    · exact Or.inl ⟨hx.1, h'⟩
    · exact Or.inr ⟨hx.2, h'⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))

/-- If more than `m` elements of `A` are at least `t`, then `A` has more than `m` elements and
`t` is at most its supremum. -/
theorem lt_card_and_le_sup_of_lt_card_filter_le {α : Type*} [SemilatticeSup α] [OrderBot α]
    [DecidableLE α] {A : Finset α} {t : α} {m : ℕ}
    (h : m < #{x ∈ A | t ≤ x}) : m < #A ∧ t ≤ A.sup id := by
  refine ⟨h.trans_le (card_filter_le _ _), ?_⟩
  obtain ⟨x, hx⟩ := card_pos.1 (Nat.zero_lt_of_lt h)
  rw [mem_filter] at hx
  exact hx.2.trans (le_sup (f := id) hx.1)

/-- The number of elements of `A` that are at least `x` drops from `x` to `x + 1` exactly when
`x ∈ A`. -/
theorem card_filter_le_succ_lt_iff (A : Finset ℕ) (x : ℕ) :
    #{y ∈ A | x + 1 ≤ y} < #{y ∈ A | x ≤ y} ↔ x ∈ A := by
  refine ⟨fun h ↦ ?_, fun hx ↦ card_lt_card ⟨monotone_filter_right _ fun _ _ hy ↦
    (Nat.le_succ x).trans hy, fun h ↦ ?_⟩⟩
  · obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card h
    simp only [mem_filter, not_and, not_le] at hy hy'
    obtain rfl : y = x := by have := hy' hy.1; omega
    exact hy.1
  · exact Nat.not_succ_le_self x (mem_filter.1 (h (mem_filter.2 ⟨hx, le_rfl⟩))).2

/-- A finite set of naturals is determined by the numbers of its elements above each threshold. -/
theorem eq_of_forall_card_filter_le_eq {A B : Finset ℕ}
    (h : ∀ t, #{x ∈ A | t ≤ x} = #{x ∈ B | t ≤ x}) : A = B := by
  ext x
  rw [← card_filter_le_succ_lt_iff, ← card_filter_le_succ_lt_iff, h, h]

end Finset
