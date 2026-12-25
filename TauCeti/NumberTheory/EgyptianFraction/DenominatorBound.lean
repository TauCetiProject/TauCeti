/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bounds from multiplicative denominator recurrences

This file records the elementary doubly exponential bound obtained when each term of a sequence is
at most a fixed constant times the product of its predecessors. This is the recurrence used after
clearing denominators in ordered unit-fraction sums.
-/

public section

namespace TauCeti

open scoped BigOperators

/-- If every `d n` is at most `k` times the product of the preceding terms, then `d n` is at most
`k ^ (2 ^ n)`. -/
theorem le_pow_two_pow_of_le_mul_prod_range (k : ℕ) (d : ℕ → ℕ)
    (n : ℕ) (hstep : ∀ m ≤ n, d m ≤ k * ∏ i ∈ Finset.range m, d i) :
    d n ≤ k ^ (2 ^ n) := by
  have hprod : ∀ m ≤ n, k * ∏ i ∈ Finset.range m, d i ≤ k ^ (2 ^ m) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have ih := ih (by omega)
      calc
        k * ∏ i ∈ Finset.range (m + 1), d i = (k * ∏ i ∈ Finset.range m, d i) * d m := by
          rw [Finset.prod_range_succ, mul_assoc]
        _ ≤ k ^ (2 ^ m) * k ^ (2 ^ m) := Nat.mul_le_mul ih ((hstep m (by omega)).trans ih)
        _ = k ^ (2 ^ (m + 1)) := by ring
  exact (hstep n le_rfl).trans (hprod n le_rfl)

/-- If, for every `m ≤ n`, the residual unit-fraction sum `1 - ∑ i ∈ range m, 1 / d i` is at most
`k / d m`, and multiplying it by the product `∏ i ∈ range m, d i` of the preceding denominators
gives at least `1`, then `d n ≤ k ^ (2 ^ n)`. In the ordered unit-fraction setting, this product
is a positive integer. -/
theorem denominator_le_pow_two_pow_of_residual (k : ℕ) (d : ℕ → ℕ) (n : ℕ)
    (hlower : ∀ m ≤ n, (1 : ℚ) ≤
      ((∏ i ∈ Finset.range m, d i : ℕ) : ℚ) * (1 - ∑ i ∈ Finset.range m, (1 : ℚ) / d i))
    (hupper : ∀ m ≤ n,
      1 - ∑ i ∈ Finset.range m, (1 : ℚ) / d i ≤ (k : ℚ) / d m) :
    d n ≤ k ^ (2 ^ n) := by
  refine le_pow_two_pow_of_le_mul_prod_range k d n fun m hm ↦ ?_
  have hbound : (1 : ℚ) ≤ ((∏ i ∈ Finset.range m, d i : ℕ) : ℚ) * ((k : ℚ) / d m) :=
    (hlower m hm).trans (mul_le_mul_of_nonneg_left (hupper m hm) (Nat.cast_nonneg _))
  rcases (d m).eq_zero_or_pos with h0 | hdm
  · simp only [h0, Nat.cast_zero, div_zero, mul_zero] at hbound
    exact absurd hbound (not_le.2 zero_lt_one)
  · have hdm' : (0 : ℚ) < d m := Nat.cast_pos.2 hdm
    have hcast : (d m : ℚ) ≤ ((k * ∏ i ∈ Finset.range m, d i : ℕ) : ℚ) := by
      rw [Nat.cast_mul, mul_comm]
      rwa [mul_div_assoc', le_div_iff₀ hdm', one_mul] at hbound
    exact_mod_cast hcast

end TauCeti
