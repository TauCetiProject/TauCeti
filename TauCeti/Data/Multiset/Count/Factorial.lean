/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# Factorials of the multiplicities of a multiset

For a multiset `s`, the product `∏ᵢ (count i s)!` over the distinct elements `i` of `s` is the
order of the stabilizer of an arrangement of `s` in a row. This file records how it changes when
one copy of an element is removed, and the divisibility behind the integrality of the Waring
coefficients.

## Main results

* `Multiset.prod_factorial_count_eq_count_mul_erase`: removing one copy of an element `i` of `s`
  divides `∏ⱼ (count j s)!` by `count i s`.
* `Multiset.prod_factorial_count_dvd_sum_mul_factorial`: for a multiset `s` of natural numbers,
  `∏ᵢ (count i s)!` divides `s.sum * (card s - 1)!`.
-/

public section

open Nat

namespace Multiset

/-- Removing one copy of an element `i` of `s` divides the product of the factorials of the
multiplicities by `count i s`: `∏ⱼ (count j s)! = count i s * ∏ⱼ (count j (s.erase i))!`. -/
theorem prod_factorial_count_eq_count_mul_erase {α : Type*} [DecidableEq α] (s : Multiset α)
    {i : α} (hi : i ∈ s) :
    ∏ j ∈ s.toFinset, (s.count j)! =
      s.count i * ∏ j ∈ (s.erase i).toFinset, ((s.erase i).count j)! := by
  have h := Finsupp.prod_factorial_add_single (R := ℕ) (toFinsupp (s.erase i)) i
  rw [← toFinsupp_singleton, ← toFinsupp_add, add_comm, singleton_add, cons_erase hi] at h
  simpa [Finsupp.prod, count_erase_self, one_le_count_iff_mem.mpr hi] using h

/-- For a multiset `s` of natural numbers, `∏ᵢ (count i s)!` divides `s.sum * (card s - 1)!`.

The argument is adapted from `prod_factorial_dvd` in B. Braams,
[lean-POLY](https://github.com/bjbraams/lean-POLY), `POLY/Symmetric/PowerSum.lean`. -/
theorem prod_factorial_count_dvd_sum_mul_factorial (s : Multiset ℕ) :
    ∏ i ∈ s.toFinset, (s.count i)! ∣ s.sum * (card s - 1)! := by
  -- Write `s.sum = ∑ᵢ count i s * i`; each summand is divisible, through the multinomial
  -- coefficient of the multiplicities of `s.erase i`.
  rw [Finset.sum_multiset_count, Finset.sum_mul]
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hi' := mem_toFinset.1 hi
  have hfac : ∏ j ∈ (s.erase i).toFinset, ((s.erase i).count j)! ∣ (card s - 1)! := by
    have h := Dvd.intro_left _ (s.erase i).countPerms_mul_prod_factorial
    rwa [card_erase_of_mem hi', ← Nat.sub_one] at h
  rw [prod_factorial_count_eq_count_mul_erase s hi', smul_eq_mul, mul_assoc]
  exact mul_dvd_mul_left _ (hfac.mul_left _)

end Multiset
