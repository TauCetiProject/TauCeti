/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Factorials as products over a range

Product formulas for factorials:

* `Nat.cast_prod_range_add_mul_factorial`: in a commutative semiring,
  `(α + 1) ⋯ (α + n) · α! = (α + n)!`, the cast of `Nat.factorial_mul_ascFactorial`.
* `Nat.cast_centralBinom_eq_prod_range_add_mul_factorial_div`: in a field of characteristic zero,
  `(2α choose α) = (α + 1) ⋯ (α + n) · (2α)! / (α! (α + n)!)`.
* `Nat.prod_range_factorial_mul_prod_range_add_factorial`:
  `∏_{i < n} i! · ∏_{i < n} (i + n)! = ∏_{i < n} (2i)! (2i + 1)!`, both sides being
  `0! 1! ⋯ (2n - 1)!`.
* `Nat.four_pow_mul_prod_range_add_three_halves_mul_factorial`: in a field in which `2 ≠ 0`,
  `4 ^ n · (3/2) (5/2) ⋯ (n + 1/2) · n! = (2n + 1)!`, since `4 ^ n (3/2) ⋯ (n + 1/2)` is the
  product `2 ^ n · 3 · 5 ⋯ (2n + 1)` and `2 ^ n n!` is the product of the even numbers up to `2n`.
* `Finset.factorial_card_le_prod_id`: a finite set of positive natural numbers has product at
  least the factorial of its cardinality, the product `1 · 2 ⋯ n` being the least.
-/

public section

open Finset

namespace Nat

/-- `(α + 1) ⋯ (α + n) · α! = (α + n)!` in a commutative semiring. -/
theorem cast_prod_range_add_mul_factorial {R : Type*} [CommSemiring R] (α n : ℕ) :
    (∏ m ∈ range n, ((α : R) + ((m : R) + 1))) * α.factorial = (α + n).factorial := by
  rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
  push_cast
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun m _ => by ring

/-- `(2α choose α) = (α + 1) ⋯ (α + n) · (2α)! / (α! (α + n)!)` in a field of characteristic
zero. -/
theorem cast_centralBinom_eq_prod_range_add_mul_factorial_div {K : Type*} [Field K] [CharZero K]
    (α n : ℕ) :
    (α.centralBinom : K) = (∏ m ∈ range n, ((α : K) + ((m : K) + 1))) *
      (((2 * α).factorial : K) / ((α.factorial : K) * (α + n).factorial)) := by
  have hfac (m : ℕ) : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hcb : (α.centralBinom : K) * α.factorial * α.factorial = (2 * α).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * α) (k := α) (by omega)
    rw [Nat.sub_eq_of_eq_add (two_mul α), ← Nat.centralBinom_eq_two_mul_choose] at h
    rw [← h]
    push_cast
    ring
  rw [mul_div_assoc', eq_div_iff (mul_ne_zero (hfac _) (hfac _))]
  linear_combination (-((α.centralBinom : K) * α.factorial)) *
      cast_prod_range_add_mul_factorial (R := K) α n +
    (∏ m ∈ range n, ((α : K) + ((m : K) + 1))) * hcb

/-- `0! 1! ⋯ (n - 1)! · n! (n + 1)! ⋯ (2n - 1)! = 0! 1! ⋯ (2n - 1)!`, with the right side
grouped in pairs `(2i)! (2i + 1)!`. -/
theorem prod_range_factorial_mul_prod_range_add_factorial (n : ℕ) :
    (∏ i ∈ range n, i.factorial) * ∏ i ∈ range n, (i + n).factorial =
      ∏ i ∈ range n, (2 * i).factorial * (2 * i + 1).factorial := by
  have h : ∏ i ∈ range n, (i + n).factorial = ∏ i ∈ range n, (n + i).factorial :=
    prod_congr rfl fun i _ => by rw [Nat.add_comm]
  rw [h, ← prod_range_add, ← two_mul, prod_range_two_mul, prod_mul_distrib]

/-- `4 ^ n · (3/2) (5/2) ⋯ (n + 1/2) · n! = (2n + 1)!` in a field in which `2 ≠ 0`. -/
theorem four_pow_mul_prod_range_add_three_halves_mul_factorial {K : Type*} [Field K]
    [NeZero (2 : K)] (n : ℕ) :
    (4 : K) ^ n * (∏ k ∈ range n, ((k : K) + 3 / 2)) * n.factorial = (2 * n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (2 * (n + 1) + 1).factorial = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
      rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
    rw [prod_range_succ, Nat.factorial_succ, h]
    push_cast
    linear_combination (4 * ((n : K) + 3 / 2) * (n + 1)) * ih +
      6 * ((n : K) + 1) * ((2 * n + 1).factorial : K) * h2

end Nat

namespace Finset

/-- The product of `n` distinct positive natural numbers is at least `n!`: the `m`-th smallest of
them is at least `m`. -/
theorem factorial_card_le_prod_id {s : Finset ℕ} (hs : 0 ∉ s) : (#s).factorial ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m t hlt ih =>
    have hm : m ∉ t := fun h ↦ lt_irrefl m (hlt m h)
    -- `t` lies in `(0, m)`, so `m` exceeds the cardinality of `t`
    have hcard : #t + 1 ≤ m := by
      have := card_le_card fun x hx ↦ mem_Ioo.2
        ⟨Nat.pos_of_ne_zero fun h ↦ hs (h ▸ mem_insert_of_mem hx), hlt x hx⟩
      have hm0 : m ≠ 0 := fun h ↦ hs (h ▸ mem_insert_self m t)
      rw [Nat.card_Ioo] at this
      omega
    rw [card_insert_of_notMem hm, prod_insert hm, Nat.factorial_succ]
    exact Nat.mul_le_mul hcard (ih fun h ↦ hs (mem_insert_of_mem h))

end Finset
