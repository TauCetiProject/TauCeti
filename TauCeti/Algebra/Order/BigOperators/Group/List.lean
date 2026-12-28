/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.List.Sort

/-!
# Gaps between prefix products

In a canonically ordered monoid, prefix products `(L.take k).prod` grow with `k`
(`List.monotone_prod_take`). If every entry of `L` is at least `c`, then a later prefix product
exceeds an earlier one by a factor of at least `c`, as long as the earlier prefix stops before
the end of the list: `List.prod_take_mul_le_prod_take`, and additively
`List.sum_take_add_le_sum_take`. For natural numbers the same gap holds between prefix sums
shifted by integer multiples of the total sum, both within and across periods.

## Prefix sums of a decreasing list

The first `k` entries of a weakly decreasing list have the largest sum among all choices of `k`
of its entries (`List.SortedGE.sum_le_sum_take`).
-/

public section

namespace List

variable {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] [CanonicallyOrderedMul M]

/-- If every entry of `L` is at least `c`, then for `j < k` with `j < L.length` the prefix
product `(L.take k).prod` is at least `(L.take j).prod * c`. -/
@[to_additive /-- If every entry of `L` is at least `c`, then for `j < k` with `j < L.length`
the prefix sum `(L.take k).sum` is at least `(L.take j).sum + c`. -/]
theorem prod_take_mul_le_prod_take {L : List M} {c : M} (h : ∀ a ∈ L, c ≤ a) {j k : ℕ}
    (hjk : j < k) (hj : j < L.length) : (L.take j).prod * c ≤ (L.take k).prod :=
  calc (L.take j).prod * c ≤ (L.take j).prod * L[j] := by
        gcongr
        exact h _ (getElem_mem hj)
    _ = (L.take (j + 1)).prod := (prod_take_succ L j hj).symm
    _ ≤ (L.take k).prod := monotone_prod_take L hjk

variable {L : List ℕ} {c j k : ℕ}

/-- In a later period, every prefix sum is at least `c` above any proper prefix sum
of the earlier period if each entry is at least `c`. -/
theorem sum_take_add_mul_sum_add_le_of_period_lt (h : ∀ a ∈ L, c ≤ a)
    (hj : j < L.length) {u v : ℤ} (huv : u < v) :
    ((L.take j).sum : ℤ) + u * L.sum + c ≤ (L.take k).sum + v * L.sum := by
  have hgap := sum_take_add_le_sum_take h hj hj
  rw [take_length] at hgap
  have hperiod := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt huv)
    (Int.natCast_nonneg L.sum)
  rw [Int.add_mul, Int.one_mul] at hperiod
  omega

/-- Within one period, increasing the index of a proper prefix increases its shifted sum
by at least `c` if each entry is at least `c`. -/
theorem sum_take_add_mul_sum_add_le_of_index_lt (h : ∀ a ∈ L, c ≤ a)
    (hj : j < L.length) (hjk : j < k) (u : ℤ) :
    ((L.take j).sum : ℤ) + u * L.sum + c ≤ (L.take k).sum + u * L.sum := by
  have hgap := sum_take_add_le_sum_take h hjk hj
  omega

section Sum

variable {α : Type*} [AddCommMonoid α] [Preorder α] [AddLeftMono α]

/-- Along a weakly decreasing list `l`, the sum of a submultiset `t` of the entries is at most the
sum of the first `card t` entries. -/
theorem SortedGE.sum_le_sum_take {l : List α} (hl : l.SortedGE) {t : Multiset α} (ht : t ≤ l) :
    t.sum ≤ (l.take (Multiset.card t)).sum := by
  classical
  induction l generalizing t with
  | nil => simp [Multiset.le_zero.1 ht]
  | cons a l ih =>
    rw [sortedGE_iff_pairwise, pairwise_cons, ← sortedGE_iff_pairwise] at hl
    rw [← Multiset.cons_coe] at ht
    by_cases ha : a ∈ t
    · -- The largest entry `a` is used: remove it from both sides.
      have ht' : t.erase a ≤ l := by simpa using Multiset.erase_le_erase a ht
      rw [← Multiset.cons_erase ha, Multiset.sum_cons, Multiset.card_cons, take_succ_cons,
        sum_cons]
      exact add_le_add le_rfl (ih hl.2 ht')
    · -- Otherwise any entry `b` of `t` is at most `a`, which takes its place.
      rw [Multiset.le_cons_of_notMem ha] at ht
      rcases Multiset.empty_or_exists_mem t with rfl | ⟨b, hb⟩
      · simp
      have ht' : t.erase b ≤ l := (Multiset.erase_le b t).trans ht
      rw [← Multiset.cons_erase hb, Multiset.sum_cons, Multiset.card_cons, take_succ_cons,
        sum_cons]
      exact add_le_add (hl.1 b (Multiset.mem_coe.1 (Multiset.mem_of_le ht hb))) (ih hl.2 ht')

end Sum

end List
