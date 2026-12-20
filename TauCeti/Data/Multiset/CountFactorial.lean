/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Factorials of the multiplicities of a multiset

For a multiset `s`, the product `∏ᵢ (count i s)!` over the distinct elements `i` of `s` is the
order of the stabilizer of an arrangement of `s` in a row. This file records how it changes when
one copy of an element is removed, and the divisibility behind the integrality of the Waring
coefficients, together with the sum of the complements `s.sum - x` of the elements `x` of a
multiset of natural numbers, which enters their recursion.

## Main results

* `Multiset.prod_factorial_count_eq_count_mul_erase`: removing one copy of an element `i` of `s`
  divides `∏ⱼ (count j s)!` by `count i s`.
* `Multiset.prod_factorial_count_dvd_sum_mul_factorial`: for a multiset `s` of natural numbers,
  `∏ᵢ (count i s)!` divides `s.sum * (card s - 1)!`.
* `Multiset.sum_map_sum_sub`: `∑_{x ∈ s} (s.sum - x) = (card s - 1) s.sum` for a multiset `s` of
  natural numbers.
-/

public section

open Nat

namespace Multiset

/-- Removing one copy of an element `i` of `s` divides the product of the factorials of the
multiplicities by `count i s`: `∏ⱼ (count j s)! = count i s * ∏ⱼ (count j (s.erase i))!`. -/
theorem prod_factorial_count_eq_count_mul_erase {α : Type*} [DecidableEq α] {s : Multiset α}
    {i : α} (hi : i ∈ s) :
    ∏ j ∈ s.toFinset, (s.count j)! =
      s.count i * ∏ j ∈ (s.erase i).toFinset, ((s.erase i).count j)! := by
  have hsub : (s.erase i).toFinset ⊆ s.toFinset := fun j hj ↦
    mem_toFinset.2 (mem_of_mem_erase (mem_toFinset.1 hj))
  -- An element of `s` that is no longer in `s.erase i` contributes `0! = 1`.
  rw [Finset.prod_subset hsub (f := fun j ↦ ((s.erase i).count j)!) fun j _ hj ↦ by
      rw [count_eq_zero_of_notMem (mt mem_toFinset.2 hj), factorial_zero],
    ← Finset.mul_prod_erase _ _ (mem_toFinset.2 hi),
    ← Finset.mul_prod_erase _ (fun j ↦ ((s.erase i).count j)!) (mem_toFinset.2 hi),
    count_erase_self, ← mul_assoc, mul_factorial_pred (count_ne_zero.2 hi)]
  refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
  rw [count_erase_of_ne (Finset.ne_of_mem_erase hj)]

/-- For a multiset `s` of natural numbers, `∏ᵢ (count i s)!` divides `s.sum * (card s - 1)!`. -/
theorem prod_factorial_count_dvd_sum_mul_factorial (s : Multiset ℕ) :
    ∏ i ∈ s.toFinset, (s.count i)! ∣ s.sum * (card s - 1)! := by
  -- Write `s.sum = ∑ᵢ count i s * i`; each summand is divisible, through the multinomial
  -- coefficient of the multiplicities of `s.erase i`.
  rw [Finset.sum_multiset_count, Finset.sum_mul]
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hi' := mem_toFinset.1 hi
  have hfac : ∏ j ∈ (s.erase i).toFinset, ((s.erase i).count j)! ∣ (card s - 1)! := by
    have h := Nat.prod_factorial_dvd_factorial_sum (s.erase i).toFinset (s.erase i).count
    rwa [toFinset_sum_count_eq, card_erase_of_mem hi', ← Nat.sub_one] at h
  rw [prod_factorial_count_eq_count_mul_erase hi', smul_eq_mul, mul_assoc]
  exact mul_dvd_mul_left _ (hfac.mul_left _)

/-- `∑_{x ∈ s} (s.sum - x) = (card s - 1) s.sum` for a multiset `s` of natural numbers. -/
theorem sum_map_sum_sub (s : Multiset ℕ) :
    (s.map (s.sum - ·)).sum = (s.card - 1) * s.sum := by
  have h : (s.map (s.sum - ·)).sum + s.sum = s.card * s.sum := by
    conv_lhs => enter [2]; rw [← Multiset.map_id' s]
    rw [← Multiset.sum_map_add, Multiset.map_congr rfl fun x hx ↦
      Nat.sub_add_cancel (Multiset.le_sum_of_mem hx), Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul]
  rw [Nat.sub_one_mul]
  omega

end Multiset
