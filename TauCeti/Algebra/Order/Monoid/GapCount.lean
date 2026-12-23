/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the short gaps of a nondecreasing sequence

A nondecreasing sequence `t` in a linearly ordered additive monoid increases by more than `δ` across
every gap `[t j, t (j + 1)]` that is not short, that is, with `t j + δ < t (j + 1)`. Hence
`t 0 + n δ` is at most `t n + c δ`, where `c` is the number of short gaps among the first `n`
(`Monotone.add_nsmul_le_add_card_filter_nsmul`). If `t n` is small compared with `n δ`, many of the
first `n` gaps are therefore short. No cancellation is assumed, so the statement applies to times
with values in `WithTop`.
-/

public section

/-- For a nondecreasing sequence `t`, `t 0 + n δ` is at most `t n + c δ`, where `c` is the number of
the first `n` gaps with `t (j + 1) ≤ t j + δ`. -/
theorem Monotone.add_nsmul_le_add_card_filter_nsmul {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {t : ℕ → α} (ht : Monotone t) (δ : α) (n : ℕ) :
    t 0 + n • δ ≤ t n + ((Finset.range n).filter fun j ↦ t (j + 1) ≤ t j + δ).card • δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, succ_nsmul, ← add_assoc]
    split_ifs with hgap
    · rw [Finset.card_insert_of_notMem (by simp), succ_nsmul, ← add_assoc]
      grw [ih, ht n.le_succ]
    · grw [ih, add_right_comm, (not_le.1 hgap).le]
