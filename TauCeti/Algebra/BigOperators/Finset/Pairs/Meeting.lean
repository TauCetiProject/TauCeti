/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin

/-!
# Counting the increasing pairs that meet a finite set

For a finite set `s` of a finite linear order, the pairs `i < j` with `i ∈ s` or `j ∈ s` are those
not contained in `sᶜ`, so their number depends only on the size of `s`. In `Fin n` it is
`(n - 1) + (n - 2) + ⋯ + (n - #s)`, the value for the first `#s` indices. This is the largest total
score of `#s` players in a tournament on `n` players. If some of the games `i < j` are always won
by `i`, the players of `s` can only score less.

## Main results

* `Finset.sum_sum_Ioi_mem_or_mem_add_choose_card_compl`: the increasing pairs meeting `s` and the
  increasing pairs inside `sᶜ` are together all `(Fintype.card ι).choose 2` increasing pairs.
* `Finset.sum_sum_Ioi_mem_or_mem_eq_prefixSum`: the number of pairs `i < j` of `Fin n` meeting `s`
  is `(n - 1) + (n - 2) + ⋯ + (n - #s)`.
* `Finset.sum_sum_Ioi_ite_mem_le_sum_sum_Ioi_mem_or_mem`: requiring `i ∈ s` for some of the pairs
  `i < j` can only lower the number of pairs meeting `s`, and
  `Finset.sum_sum_Ioi_ite_mem_lt_sum_sum_Ioi_mem_or_mem` lowers it strictly if a pair is lost.
-/

public section

namespace Finset

/-- The pairs `i < j` meeting a finite set `s` and the pairs `i < j` inside its complement are
together all the `(Fintype.card ι).choose 2` increasing pairs. -/
theorem sum_sum_Ioi_mem_or_mem_add_choose_card_compl {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] (s : Finset ι) :
    (∑ i, ∑ j ∈ Ioi i, if i ∈ s ∨ j ∈ s then 1 else 0) + (#sᶜ).choose 2 =
      (Fintype.card ι).choose 2 := by
  rw [← sum_finset_product' {p : ι × ι | p.1 < p.2} univ Ioi (by simp)
    (f := fun i j ↦ if i ∈ s ∨ j ∈ s then 1 else 0), sum_boole, Nat.cast_id,
    ← card_product_filter_lt, ← Fintype.card_product_filter_lt, ← card_filter_add_card_filter_not
      (s := ({p : ι × ι | p.1 < p.2} : Finset _)) (fun p ↦ p.1 ∈ s ∨ p.2 ∈ s)]
  congr 2
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_product, mem_compl, not_or]
  tauto

/-- The number of pairs `i < j` of indices in `Fin n` meeting a set `s` of `k` indices is
`(n - 1) + (n - 2) + ⋯ + (n - k)`. In particular it depends only on the size of `s`. -/
theorem sum_sum_Ioi_mem_or_mem_eq_prefixSum {n : ℕ} (s : Finset (Fin n)) :
    (∑ i, ∑ j ∈ Ioi i, if i ∈ s ∨ j ∈ s then 1 else 0) =
      TauCeti.prefixSum #s fun j : Fin n ↦ n - 1 - (j : ℕ) := by
  -- By the count over the complement, `s` can be replaced by the first `#s` indices.
  set t := univ.filter fun j : Fin n ↦ (j : ℕ) < #s
  have ht : #t = #s := by
    rw [Fin.card_filter_val_lt, min_eq_right (by simpa using card_le_univ s)]
  have hs := sum_sum_Ioi_mem_or_mem_add_choose_card_compl s
  rw [← sum_sum_Ioi_mem_or_mem_add_choose_card_compl t, card_compl, card_compl, ht,
    add_left_inj] at hs
  rw [hs, TauCeti.prefixSum_def, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [sum_congr rfl fun j _ ↦ (by simp [t, hi] : (if i ∈ t ∨ j ∈ t then 1 else 0) = 1)]
    simp [Fin.card_Ioi]
  · refine sum_eq_zero fun j hj ↦ ?_
    have hij : (i : ℕ) < j := Fin.lt_def.mp (mem_Ioi.mp hj)
    simp only [t, mem_filter, mem_univ, true_and]
    split_ifs with h
    · omega
    · rfl

/-- Counting the pairs `i < j` that satisfy `p i j` only when `i ∈ s`, and the others when they
meet `s`, gives at most the number of increasing pairs meeting `s`. -/
theorem sum_sum_Ioi_ite_mem_le_sum_sum_Ioi_mem_or_mem {ι : Type*} [Fintype ι] [Preorder ι]
    [LocallyFiniteOrderTop ι] [DecidableEq ι] (s : Finset ι) (p : ι → ι → Prop)
    [∀ i j, Decidable (p i j)] :
    (∑ i, ∑ j ∈ Ioi i,
      if p i j then (if i ∈ s then 1 else 0) else (if i ∈ s ∨ j ∈ s then 1 else 0)) ≤
      ∑ i, ∑ j ∈ Ioi i, if i ∈ s ∨ j ∈ s then 1 else 0 :=
  sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by split_ifs <;> simp_all

/-- The bound `Finset.sum_sum_Ioi_ite_mem_le_sum_sum_Ioi_mem_or_mem` is strict as soon as some pair
`i < j` satisfying `p i j` has `i ∉ s` and `j ∈ s`. -/
theorem sum_sum_Ioi_ite_mem_lt_sum_sum_Ioi_mem_or_mem {ι : Type*} [Fintype ι] [Preorder ι]
    [LocallyFiniteOrderTop ι] [DecidableEq ι] (s : Finset ι) (p : ι → ι → Prop)
    [∀ i j, Decidable (p i j)] {i j : ι} (hij : i < j) (hp : p i j) (hi : i ∉ s) (hj : j ∈ s) :
    (∑ i, ∑ j ∈ Ioi i,
      if p i j then (if i ∈ s then 1 else 0) else (if i ∈ s ∨ j ∈ s then 1 else 0)) <
      ∑ i, ∑ j ∈ Ioi i, if i ∈ s ∨ j ∈ s then 1 else 0 :=
  sum_lt_sum (fun i _ ↦ sum_le_sum fun j _ ↦ by split_ifs <;> simp_all)
    ⟨i, mem_univ i, sum_lt_sum (fun j _ ↦ by split_ifs <;> simp_all)
      ⟨j, mem_Ioi.mpr hij, by simp [hp, hi, hj]⟩⟩

end Finset
