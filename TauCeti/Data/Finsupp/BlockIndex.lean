/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
import Mathlib.Order.Interval.Finset.Nat

/-!
# The block of a finitely supported sequence containing a given element

Let `c 0, c 1, …` be a finitely supported sequence of natural numbers, or of elements of any
canonically linearly ordered additive monoid. Its partial sums cut the elements less than the total
`c.degree` into consecutive blocks: block `k` consists of the `m` with
`c 0 + ⋯ + c (k - 1) ≤ m < c 0 + ⋯ + c k`. We define the index `Finsupp.blockIndex c m` of the block
containing `m`. As a function of `m` it is the inverse of the partial sums, in the sense of
`Finsupp.blockIndex_lt_iff`.

For example, the sequence `2, 0, 1` has the blocks `{0, 1}`, `∅` and `{2}`, so the numbers `0`, `1`
and `2` have the block indices `0`, `0` and `2`. For the blocks of a composition of `n`, followed by
zeros, and `m < n` the block index is `Composition.index`; here a block may be empty.

## Main definitions

* `Finsupp.blockIndex c m`: the index of the block of `c` containing `m`.

## Main results

* `Finsupp.monotone_blockIndex`: the block index is monotone.
* `Finsupp.blockIndex_lt_iff`, `Finsupp.le_blockIndex_iff`: comparing the block index of `m` with
  `k` amounts to comparing `m` with `c 0 + ⋯ + c (k - 1)`.
* `Finsupp.blockIndex_eq_iff`: the block index of `m` is `k` exactly when `m` lies in block `k`.
* `Finsupp.card_filter_blockIndex_eq`: for a sequence of natural numbers, block `k` has `c k`
  elements.

## References

* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The block index generalizes
  `EnumerativeCombinatorics.rowBlockIndex`, with `EnumerativeCombinatorics.rowBlockIndex_mono` and
  `EnumerativeCombinatorics.rowBlockIndex_eq_iff`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/StandardizationJdt.lean`, where the
  sequence consists of the row lengths of a Young diagram.
-/

public section

namespace Finsupp

variable {M : Type*} [AddCommMonoid M]

section Preorder

variable [Preorder M]

open scoped Classical in
/-- The index of the block containing `m` when the elements less than `c.degree` are cut into the
consecutive blocks `[c 0 + ⋯ + c (k - 1), c 0 + ⋯ + c k)`. If `M` is canonically ordered and
`m < c.degree`, then this is the least `k` with `m < c 0 + ⋯ + c k`. For other `m` the value has no
meaning; it is chosen so that the function is monotone. -/
noncomputable def blockIndex (c : ℕ →₀ M) (m : M) : ℕ :=
  Nat.find (p := fun k => m < ∑ i ∈ Finset.range (k + 1), c i ∨
      c.degree ≤ ∑ i ∈ Finset.range k, c i) <| by
    obtain ⟨n, hn⟩ := c.support.exists_nat_subset_range
    refine ⟨n, .inr (le_of_eq ?_)⟩
    rw [degree_apply]
    exact Finset.sum_subset hn fun _ _ => notMem_support_iff.mp

/-- The block index is monotone. -/
theorem monotone_blockIndex (c : ℕ →₀ M) : Monotone c.blockIndex := fun _ _ h => by
  classical exact Nat.find_mono fun _ hk => hk.imp_left h.trans_lt

/-- The block index of `m` is less than `k` exactly when `m` is less than the sum of the first `k`
terms. -/
theorem blockIndex_lt_iff [CanonicallyOrderedAdd M] {c : ℕ →₀ M} {m : M} {k : ℕ}
    (hm : m < c.degree) : c.blockIndex m < k ↔ m < ∑ i ∈ Finset.range k, c i := by
  classical
  have hmono : Monotone fun n => ∑ i ∈ Finset.range n, c i :=
    (Finset.sum_mono_set c).comp Finset.range_mono
  rw [blockIndex, Nat.find_lt_iff]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact h.trans_le (hmono hj)
    · exact (hm.trans_le h).trans_le (hmono hj.le)
  · intro h
    obtain _ | k := k
    · simp at h
    · exact ⟨k, k.lt_succ_self, .inl h⟩

end Preorder

section LinearOrder

variable [LinearOrder M] [CanonicallyOrderedAdd M] {c : ℕ →₀ M} {m : M} {k : ℕ}

/-- The block index of `m` is at least `k` exactly when `m` is at least the sum of the first `k`
terms. -/
theorem le_blockIndex_iff (hm : m < c.degree) :
    k ≤ c.blockIndex m ↔ ∑ i ∈ Finset.range k, c i ≤ m := by
  rw [← not_lt, blockIndex_lt_iff hm, not_lt]

/-- **The block index of `m` is `k` exactly when `m` lies in block `k`.** -/
theorem blockIndex_eq_iff (hm : m < c.degree) :
    c.blockIndex m = k ↔
      m ∈ Set.Ico (∑ i ∈ Finset.range k, c i) (∑ i ∈ Finset.range (k + 1), c i) := by
  rw [Set.mem_Ico, ← le_blockIndex_iff hm, ← blockIndex_lt_iff hm, Nat.lt_succ_iff, and_comm,
    le_antisymm_iff]

end LinearOrder

/-- **Block `k` has `c k` elements.** -/
theorem card_filter_blockIndex_eq (c : ℕ →₀ ℕ) (k : ℕ) :
    ((Finset.range c.degree).filter (c.blockIndex · = k)).card = c k := by
  have hle : ∑ i ∈ Finset.range (k + 1), c i ≤ c.degree := by
    rw [degree_apply]
    exact Finset.sum_le_sum_of_ne_zero fun i _ hi => mem_support_iff.mpr hi
  have h : (Finset.range c.degree).filter (c.blockIndex · = k) =
      Finset.Ico (∑ i ∈ Finset.range k, c i) (∑ i ∈ Finset.range (k + 1), c i) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun hm => (blockIndex_eq_iff hm.1).mp hm.2, fun hm =>
      ⟨hm.2.trans_le hle, (blockIndex_eq_iff (hm.2.trans_le hle)).mpr hm⟩⟩
  rw [h, Nat.card_Ico, Finset.sum_range_succ, Nat.add_sub_cancel_left]

end Finsupp
