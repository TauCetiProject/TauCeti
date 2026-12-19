/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Products along arithmetic progressions

The product of the first `n` terms `b, b + c, …, b + (n - 1) c` of a nonnegative arithmetic
progression is at most the `n`-th power of their mean `b + c (n - 1) / 2`
(`TauCeti.prod_range_add_mul_le_pow`). This is the AM-GM inequality for an arithmetic
progression; it follows by pairing the terms `k` and `n - 1 - k`, whose product is at most the
square of the mean.

Products of this kind bound mixed derivatives with distinct coordinates: the derivative of
order `n` of a power of exponent `z` carries the coefficient `z (z - 2) ⋯ (z - 2 (n - 1))`. Summed
over the subsets `A` of a finite set `s`, the products `∏_{k < |A|} (x + c k)` are at most
`∏_{k < |s|} (x + 1 + c k)` (`TauCeti.sum_powerset_prod_range_add_mul_le`): adding one element
to `s` multiplies the sum by at most `x + 1 + c |s|`.
-/

public section

open Finset

namespace TauCeti

variable {K : Type*}

/-- **AM-GM for an arithmetic progression**: if the terms `b + c k`, `k < n`, are nonnegative,
their product is at most the `n`-th power of their mean `b + c (n - 1) / 2`. -/
theorem prod_range_add_mul_le_pow [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b c : K}
    {n : ℕ} (h : ∀ k < n, 0 ≤ b + c * k) :
    ∏ k ∈ range n, (b + c * k) ≤ (b + c * (n - 1) / 2) ^ n := by
  rcases n with _ | n
  · simp
  rw [Nat.cast_succ, add_sub_cancel_right]
  -- Pair the term `k` with the term `n - k`: their product is at most the square of the mean.
  have hpair (k : ℕ) (hk : k ∈ range (n + 1)) : 0 ≤ (b + c * k) * (b + c * ↑(n - k)) ∧
      (b + c * k) * (b + c * ↑(n - k)) ≤ (b + c * n / 2) ^ 2 := by
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [Nat.cast_sub hkn]
    refine ⟨mul_nonneg (h k (by omega)) ?_, by nlinarith [sq_nonneg (c * (2 * k - n))]⟩
    simpa [Nat.cast_sub hkn, mul_sub] using h (n - k) (by omega)
  have hsq : (∏ k ∈ range (n + 1), (b + c * k)) ^ 2 ≤ ((b + c * n / 2) ^ (n + 1)) ^ 2 := by
    calc (∏ k ∈ range (n + 1), (b + c * k)) ^ 2
        = ∏ k ∈ range (n + 1), (b + c * k) * (b + c * ↑(n - k)) := by
          rw [sq, prod_mul_distrib, ← prod_range_reflect (fun k : ℕ ↦ b + c * (k : K)) (n + 1)]
          simp only [add_tsub_cancel_right]
      _ ≤ ∏ _k ∈ range (n + 1), (b + c * n / 2) ^ 2 :=
          prod_le_prod₀ (fun k hk ↦ (hpair k hk).1) fun k hk ↦ (hpair k hk).2
      _ = ((b + c * n / 2) ^ (n + 1)) ^ 2 := by
          rw [prod_const, card_range, ← pow_mul, ← pow_mul, mul_comm 2]
  have h0 : 0 ≤ b := by simpa using h 0 (by omega)
  have hmean : 0 ≤ b + c * n / 2 := by linarith [h n (by omega)]
  exact (abs_le_of_sq_le_sq' hsq (pow_nonneg hmean _)).2

/-- Summed over the subsets `A` of `s`, the products `∏_{k < |A|} (x + c k)` are at most
`∏_{k < |s|} (x + 1 + c k)`. -/
theorem sum_powerset_prod_range_add_mul_le {α : Type*} [CommSemiring K]
    [PartialOrder K] [IsOrderedRing K] {x c : K} (hx : 0 ≤ x) (hc : 0 ≤ c) (s : Finset α) :
    ∑ A ∈ s.powerset, ∏ k ∈ range #A, (x + c * k) ≤ ∏ k ∈ range #s, (x + 1 + c * k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hterm : ∀ A ∈ s.powerset, 0 ≤ ∏ k ∈ range #A, (x + c * k) := fun A _ ↦
      prod_nonneg fun k _ ↦ add_nonneg hx (mul_nonneg hc (Nat.cast_nonneg k))
    rw [sum_powerset_insert hi, card_insert_of_notMem hi, prod_range_succ]
    calc ∑ A ∈ s.powerset, ∏ k ∈ range #A, (x + c * k) +
          ∑ A ∈ s.powerset, ∏ k ∈ range #(insert i A), (x + c * k)
        ≤ ∑ A ∈ s.powerset, ∏ k ∈ range #A, (x + c * k) +
          ∑ A ∈ s.powerset, (∏ k ∈ range #A, (x + c * k)) * (x + c * #s) := by
          gcongr with A hA
          have hiA : i ∉ A := fun h ↦ hi (mem_powerset.1 hA h)
          rw [card_insert_of_notMem hiA, prod_range_succ]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left
              (Nat.mono_cast (card_le_card (mem_powerset.1 hA))) hc) x)
            (hterm A hA)
      _ = (∑ A ∈ s.powerset, ∏ k ∈ range #A, (x + c * k)) * (x + 1 + c * #s) := by
          rw [← sum_mul]
          ring
      _ ≤ (∏ k ∈ range #s, (x + 1 + c * k)) * (x + 1 + c * #s) :=
          mul_le_mul_of_nonneg_right ih
            (add_nonneg (add_nonneg hx zero_le_one) (mul_nonneg hc (Nat.cast_nonneg _)))

end TauCeti
