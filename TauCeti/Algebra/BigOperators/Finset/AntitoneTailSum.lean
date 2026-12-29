/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Monoid.OrderDual
import TauCeti.Algebra.BigOperators.Finset.PartialSum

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
  let g : Fin n → Mᵒᵈ := fun i ↦ OrderDual.toDual (f i.rev)
  have hg : Antitone g := fun i j hij ↦ hf ((Fin.rev_le_iff).2 (by simpa using hij))
  have hsle : #s ≤ n := by simpa using s.card_le_univ
  have h := hg.sum_le_prefixSum (sᶜ.map Fin.revPerm.toEmbedding)
  dsimp only [g] at h
  rw [card_map, card_compl, Fintype.card_fin,
    TauCeti.prefixSum_comp_rev (Nat.sub_le n #s) (fun i ↦ OrderDual.toDual (f i)),
    Nat.sub_sub_self hsle,
    sum_map] at h
  simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply, Fin.rev_rev] at h
  exact (sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ mem_filter.2 ⟨mem_univ _, hs.trans (mem_filter.1 hi).2⟩)
    (fun i _ _ ↦ hf0 i)).trans h
