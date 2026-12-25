/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Cutting a finite set into ordered blocks of given sizes

A finite subset `H` of a linear order, listed in increasing order, can be cut into consecutive
blocks of any prescribed sizes `s i` with `∑ i, s i ≤ #H`: subsets `D i ⊆ H` with `#(D i) = s i`
such that every element of `D i` is less than every element of `D j` for `i < j`.

## Main results

* `Finset.exists_orderedBlocks_card_eq`: the blocks exist.
-/

public section

namespace Finset

/-- **Ordered blocks of given sizes.** If `∑ i, s i ≤ #H`, then the finite set `H` has subsets
`D i` with `s i` elements such that every element of `D i` is less than every element of `D j`
whenever `i < j`. -/
theorem exists_orderedBlocks_card_eq {ι α : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder α]
    (H : Finset α) (s : ι → ℕ) (hs : ∑ i, s i ≤ #H) :
    ∃ D : ι → Finset α, (∀ i, D i ⊆ H) ∧ (∀ i, #(D i) = s i) ∧
      ∀ i j, i < j → ∀ a ∈ D i, ∀ b ∈ D j, a < b := by
  classical
  -- The block `i` occupies the positions from `P i` to `P i + s i` in the increasing list of `H`.
  let P (i : ι) : ℕ := ∑ k with k < i, s k
  have hP (i : ι) : P i + s i = ∑ k ∈ insert i ({k | k < i} : Finset ι), s k := by
    rw [sum_insert (by simp), add_comm]
  have hlt (i : ι) : ∀ k ∈ Ico (P i) (P i + s i), k < #H := fun k hk ↦
    (mem_Ico.1 hk).2.trans_le <| (hP i).trans_le <|
      (sum_le_sum_of_subset (subset_univ _)).trans hs
  refine ⟨fun i ↦ ((Ico (P i) (P i + s i)).attachFin (hlt i)).map
    (H.orderEmbOfFin rfl).toEmbedding, fun i a ha ↦ ?_, fun i ↦ by simp,
    fun i j hij a ha b hb ↦ ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_map.1 ha
    exact H.orderEmbOfFin_mem rfl k
  · obtain ⟨k, hk, rfl⟩ := mem_map.1 ha
    obtain ⟨l, hl, rfl⟩ := mem_map.1 hb
    rw [mem_attachFin, mem_Ico] at hk hl
    have hle : P i + s i ≤ P j := (hP i).trans_le <| sum_le_sum_of_subset <|
      insert_subset (by simpa using hij) fun k hk ↦ by
        simpa using (mem_filter.1 hk).2.trans hij
    exact (H.orderEmbOfFin rfl).strictMono (Fin.lt_def.2 (hk.2.trans_le (hle.trans hl.1)))

end Finset
