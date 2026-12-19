/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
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
  have hprod : ∀ m ≤ n + 1, ∏ i ∈ Finset.range m, d i ≤ k ^ (2 ^ m - 1) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      calc
        (∏ i ∈ Finset.range m, d i) * d m ≤
            k ^ (2 ^ m - 1) * (k * k ^ (2 ^ m - 1)) := by
          gcongr
          · exact ih (by omega)
          · exact (hstep m (by omega)).trans (Nat.mul_le_mul_left k (ih (by omega)))
        _ = k ^ (2 ^ (m + 1) - 1) := by
          rw [← pow_succ', ← pow_add, pow_succ]
          congr 1
          have hm : 1 ≤ 2 ^ m := one_le_pow₀ one_le_two
          rw [Nat.sub_add_cancel hm, Nat.mul_two]
          omega
  calc
    d n ≤ k * ∏ i ∈ Finset.range n, d i := hstep n le_rfl
    _ ≤ k * k ^ (2 ^ n - 1) := Nat.mul_le_mul_left k (hprod n (by omega))
    _ = k ^ (2 ^ n) := by
      rw [← pow_succ']
      congr 1
      exact Nat.sub_add_cancel (one_le_pow₀ one_le_two)

/-- If, for every `m ≤ n`, the residual unit-fraction sum is at most `k / d m` and multiplying it
by the product of the preceding denominators yields a positive integer, then
`d n ≤ k ^ (2 ^ n)`. -/
theorem denominator_le_pow_two_pow_of_residual (k : ℕ) (d : ℕ → ℕ) (n : ℕ)
    (hintegral : ∀ m ≤ n, ∃ t : ℕ, 0 < t ∧
      ((∏ i ∈ Finset.range m, d i : ℕ) : ℚ) *
          (1 - ∑ i ∈ Finset.range m, (1 : ℚ) / d i) = t)
    (hupper : ∀ m ≤ n,
      1 - ∑ i ∈ Finset.range m, (1 : ℚ) / d i ≤ (k : ℚ) / d m) :
    d n ≤ k ^ (2 ^ n) := by
  have hd : ∀ m ≤ n, 0 < d m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      obtain ⟨t, ht, htres⟩ := hintegral m hm
      have hprodNat : 0 < ∏ i ∈ Finset.range m, d i := Nat.pos_of_ne_zero <|
        Finset.prod_ne_zero_iff.2 fun i hi ↦ by
          have hi_lt : i < m := Finset.mem_range.1 hi
          exact (ih i hi_lt (hi_lt.le.trans hm)).ne'
      have hprod : (0 : ℚ) < (∏ i ∈ Finset.range m, d i : ℕ) := by
        exact_mod_cast hprodNat
      have hres : (0 : ℚ) < 1 - ∑ i ∈ Finset.range m, (1 : ℚ) / d i := by
        apply (mul_pos_iff_of_pos_left hprod).1
        rw [htres]
        exact_mod_cast ht
      have hdiv : (0 : ℚ) < (k : ℚ) / d m := hres.trans_le (hupper m hm)
      exact Nat.pos_of_ne_zero fun hzero ↦ by simp [hzero] at hdiv
  apply le_pow_two_pow_of_le_mul_prod_range k d n
  intro m hm
  obtain ⟨t, ht, htres⟩ := hintegral m hm
  have hprod : (0 : ℚ) ≤ (∏ i ∈ Finset.range m, d i : ℕ) := by
    exact_mod_cast Nat.zero_le (∏ i ∈ Finset.range m, d i)
  have hlower : (1 : ℚ) ≤
      ((∏ i ∈ Finset.range m, d i : ℕ) : ℚ) *
        (1 - ∑ i ∈ Finset.range m, (1 : ℚ) / d i) := by
    rw [htres]
    exact_mod_cast ht
  have hbound : (1 : ℚ) ≤
      ((∏ i ∈ Finset.range m, d i : ℕ) : ℚ) * ((k : ℚ) / d m) :=
    hlower.trans (mul_le_mul_of_nonneg_left (hupper m hm) hprod)
  have hdm : (0 : ℚ) < d m := by exact_mod_cast hd m hm
  have hcast : (d m : ℚ) ≤ (k * ∏ i ∈ Finset.range m, d i : ℕ) := by
    rw [← mul_div_assoc] at hbound
    simpa [mul_comm] using (le_div_iff₀ hdm).mp hbound
  exact_mod_cast hcast

end TauCeti
