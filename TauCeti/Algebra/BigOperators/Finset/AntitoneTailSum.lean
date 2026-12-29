/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Fintype.Fin

/-!
# Tail sums of an antitone tuple

For a nonnegative antitone tuple, deleting the first `k` terms leaves the smallest sum among all
ways of deleting at most `k` terms. This is the counterpart for tails of
`Antitone.sum_le_prefixSum` in `TauCeti.Algebra.BigOperators.Finset.PartialSum`, which compares the
sum over a set of indices with a prefix sum.

## Main results

* `Antitone.sum_filter_le_sum_compl`: the sum over the indices from `k` on is at most the sum over
  the complement of any set of at most `k` indices.
-/

public section

open Finset

/-- For a nonnegative antitone tuple, the sum over the indices from `k` on is at most the sum over
the complement of a set of at most `k` indices. -/
theorem Antitone.sum_filter_le_sum_compl {M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {n : ℕ} {f : Fin n → M} (hf : Antitone f) (hf0 : 0 ≤ f) {k : ℕ}
    {s : Finset (Fin n)} (hs : #s ≤ k) :
    ∑ i with k ≤ i.val, f i ≤ ∑ i ∈ sᶜ, f i := by
  -- The indices from `k` on that lie outside `s` contribute to both sides. The remaining indices on
  -- the left are at most as many as those on the right, and `f k` separates the two sets of values.
  have key : ∑ i ∈ s with k ≤ i.val, f i ≤ ∑ i ∈ sᶜ with ¬k ≤ i.val, f i := by
    rcases lt_or_ge k n with hk | hk
    · have hcard : #{i ∈ s | k ≤ i.val} ≤ #{i ∈ sᶜ | ¬k ≤ i.val} := by
        have hP : #{i : Fin n | i.val < k} = k := by
          rw [Fin.card_filter_val_lt, min_eq_right hk.le]
        calc #{i ∈ s | k ≤ i.val} ≤ #(s \ ({i | i.val < k} : Finset (Fin n))) :=
              card_le_card fun i hi ↦ by simpa using hi
          _ ≤ #(({i | i.val < k} : Finset (Fin n)) \ s) :=
              card_sdiff_le_card_sdiff_iff.2 (hs.trans_eq hP.symm)
          _ ≤ #{i ∈ sᶜ | ¬k ≤ i.val} := card_le_card fun i hi ↦ by simpa [and_comm] using hi
      calc ∑ i ∈ s with k ≤ i.val, f i ≤ #{i ∈ s | k ≤ i.val} • f ⟨k, hk⟩ :=
            sum_le_card_nsmul _ _ _ fun i hi ↦ hf (Fin.le_def.2 (mem_filter.1 hi).2)
        _ ≤ #{i ∈ sᶜ | ¬k ≤ i.val} • f ⟨k, hk⟩ := nsmul_le_nsmul_left (hf0 _) hcard
        _ ≤ ∑ i ∈ sᶜ with ¬k ≤ i.val, f i :=
            card_nsmul_le_sum _ _ _ fun i hi ↦
              hf (Fin.le_def.2 (not_le.1 (mem_filter.1 hi).2).le)
    · have hempty : ({i ∈ s | k ≤ i.val} : Finset (Fin n)) = ∅ :=
        filter_eq_empty_iff.2 fun i _ ↦ (i.isLt.trans_le hk).not_ge
      rw [hempty, sum_empty]
      exact sum_nonneg fun i _ ↦ hf0 i
  calc ∑ i with k ≤ i.val, f i = ∑ i ∈ s with k ≤ i.val, f i + ∑ i ∈ sᶜ with k ≤ i.val, f i := by
        simp only [sum_filter, sum_add_sum_compl]
    _ ≤ ∑ i ∈ sᶜ with ¬k ≤ i.val, f i + ∑ i ∈ sᶜ with k ≤ i.val, f i := add_le_add key le_rfl
    _ = ∑ i ∈ sᶜ, f i := by rw [add_comm, sum_filter_add_sum_filter_not]
