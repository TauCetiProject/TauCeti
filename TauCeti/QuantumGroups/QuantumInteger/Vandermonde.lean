/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Vandermonde convolution for symmetric quantum binomials

The symmetric normalization gives the convolution
`[m+n choose r]_q = ∑_{a+b=r} q^(n*a-m*b) [m choose a]_q [n choose b]_q`.
We prove it for every nonzero parameter in a semifield, including roots of unity and
`q = 1`. In particular no quantum factorial is cancelled. This is the nonnegative-upper-index
identity underlying convolution of integral Gaussian coefficients and toral weight formulas.

We also evaluate the alternating sums `∑_a (-1)^a q^(a(k+1-n)) [n choose a]_q [a+m choose k]_q`,
which vanish for `k < n`. They are the scalars in the explicit formula for Lusztig's operators on
integrable modules of a quantized enveloping algebra.

## References

* G. Lusztig, *Introduction to Quantum Groups*, §1.3, for symmetric Gaussian coefficients.
* V. Kac and P. Cheung, *Quantum Calculus*, Chapter 5, for quantum binomial identities.
-/

public section

namespace TauCeti

open Finset

variable {K : Type*} [Semifield K] {q : K}

private lemma vandermonde_step (hq : q ≠ 0) (m n a b : ℕ) {r : ℕ}
    (hab : a + b = r) :
    q ^ ((n : ℤ) * (a + 1) - (m + 1) * b) *
        quantumBinomial q (m + 1) (a + 1) * quantumBinomial q n b =
      q ^ ((m : ℤ) + n - r) *
          (q ^ ((n : ℤ) * a - m * b) *
            quantumBinomial q m a * quantumBinomial q n b) +
        q ^ (-((r : ℤ) + 1)) *
          (q ^ ((n : ℤ) * (a + 1) - m * b) *
            quantumBinomial q m (a + 1) * quantumBinomial q n b) := by
  subst r
  rw [quantumBinomial_succ_succ_zpow]
  push_cast
  simp only [mul_add, add_mul, ← mul_assoc, ← zpow_add₀ hq]
  congr 4 <;> ring

/-- **Quantum Vandermonde convolution**, in the symmetric normalization. The exponent is
`n*a-m*b`, and the formula remains valid at roots of unity because it involves no division
by quantum integers. -/
theorem quantumBinomial_add_left_eq (hq : q ≠ 0) (m n r : ℕ) :
    quantumBinomial q (m + n) r =
      ∑ p ∈ antidiagonal r, q ^ ((n : ℤ) * p.1 - (m : ℤ) * p.2) *
        quantumBinomial q m p.1 * quantumBinomial q n p.2 := by
  induction m generalizing r with
  | zero =>
    rw [zero_add, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [sum_eq_single 0]
    · simp
    · intro a _ hne
      simp [quantumBinomial_eq_zero_of_lt q (Nat.pos_of_ne_zero hne)]
    · simp
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.succ_add, quantumBinomial_succ_succ_zpow, ih, ih,
        Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [sum_congr rfl (fun p hp => vandermonde_step hq m n p.1 p.2
        (mem_antidiagonal.mp hp)), sum_add_distrib, ← mul_sum, ← mul_sum]
      simp only [Nat.cast_zero, mul_zero, zero_sub, quantumBinomial_zero_right, mul_one]
      rw [mul_add]
      have hb : q ^ (-((r : ℤ) + 1)) *
          (q ^ (-((m : ℤ) * (r + 1))) * quantumBinomial q n (r + 1)) =
            q ^ (-(((m : ℤ) + 1) * (r + 1))) * quantumBinomial q n (r + 1) := by
        rw [← mul_assoc, ← zpow_add₀ hq]
        congr 2
        ring
      rw [hb]
      ac_rfl

/-- The Pascal rule applied to the term `a + 1` of
`sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add` at `n + 1`. -/
private lemma alternating_step {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (k m : ℕ) {n a : ℕ}
    (ha : a ≤ n) :
    (-1 : K) ^ (a + 1) * q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - (n + 1 : ℕ))) *
        quantumBinomial q (n + 1) (a + 1) * quantumBinomial q (a + 1 + m) k =
      (-1 : K) ^ (a + 1) * q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - n)) *
          quantumBinomial q n (a + 1) * quantumBinomial q (a + 1 + m) k -
        q ^ ((k : ℤ) - 2 * n) * ((-1 : K) ^ a * q ^ ((a : ℤ) * (k + 1 - n)) *
          quantumBinomial q n a * quantumBinomial q (a + (m + 1)) k) := by
  have h₁ : q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - (n + 1 : ℕ))) * q⁻¹ ^ (n - a) =
      q ^ ((k : ℤ) - 2 * n) * q ^ ((a : ℤ) * (k + 1 - n)) := by
    rw [inv_pow, ← zpow_natCast q (n - a), ← zpow_neg, ← zpow_add₀ hq, ← zpow_add₀ hq,
      Nat.cast_sub ha]
    exact congrArg (q ^ ·) (by push_cast; ring)
  have h₂ : q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - (n + 1 : ℕ))) * q ^ (a + 1) =
      q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - n)) := by
    rw [← zpow_natCast q (a + 1), ← zpow_add₀ hq]
    exact congrArg (q ^ ·) (by push_cast; ring)
  rw [quantumBinomial_succ_succ', show a + (m + 1) = a + 1 + m by omega, pow_succ (-1 : K)]
  linear_combination (-1 : K) ^ a * -1 * quantumBinomial q (a + 1 + m) k *
    (quantumBinomial q n a * h₁ + quantumBinomial q n (a + 1) * h₂)

/-- An alternating convolution of quantum binomial coefficients:
`∑_(a ≤ n) (-1)^a q^(a(k+1-n)) [n choose a]_q [a+m choose k]_q` is
`(-1)^n q^(n(m+1)) [m choose k-n]_q` for `n ≤ k`, and `0` for `k < n`. -/
theorem sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add {K : Type*} [Field K]
    {q : K} (hq : q ≠ 0) (n k m : ℕ) :
    ∑ a ∈ range (n + 1), (-1 : K) ^ a * q ^ ((a : ℤ) * (k + 1 - n)) * quantumBinomial q n a *
        quantumBinomial q (a + m) k =
      if n ≤ k then (-1) ^ n * q ^ (n * (m + 1)) * quantumBinomial q m (k - n) else 0 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hlast := sum_range_succ (fun a : ℕ => (-1 : K) ^ a * q ^ ((a : ℤ) * (k + 1 - n)) *
      quantumBinomial q n a * quantumBinomial q (a + m) k) (n + 1)
    rw [quantumBinomial_eq_zero_of_lt q n.lt_succ_self, mul_zero, zero_mul, add_zero, ih,
      sum_range_succ'] at hlast
    rw [sum_range_succ', sum_congr rfl fun a ha =>
        alternating_step hq k m (Nat.lt_succ_iff.mp (mem_range.mp ha)),
      sum_sub_distrib, ← mul_sum, ih (m + 1), sub_add_eq_add_sub]
    simp only [Nat.cast_zero, zero_mul, quantumBinomial_zero_right] at hlast ⊢
    rw [hlast]
    rcases lt_trichotomy n k with h | rfl | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [ite_eq_left h.le, ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h),
        show j + (n + 1) - n = j + 1 by omega, Nat.add_sub_cancel, quantumBinomial_succ_succ_zpow]
      have h₁ : q ^ (((j + (n + 1) : ℕ) : ℤ) - 2 * n) * q ^ (n * (m + 1 + 1)) *
          q ^ (-((j : ℤ) + 1)) = q ^ (n * (m + 1)) := by
        rw [← zpow_natCast q (n * (m + 1 + 1)), ← zpow_natCast q (n * (m + 1)), ← zpow_add₀ hq,
          ← zpow_add₀ hq]
        exact congrArg (q ^ ·) (by push_cast; ring)
      have h₂ : q ^ (((j + (n + 1) : ℕ) : ℤ) - 2 * n) * q ^ (n * (m + 1 + 1)) *
          q ^ ((m : ℤ) - j) = q ^ ((n + 1) * (m + 1)) := by
        rw [← zpow_natCast q (n * (m + 1 + 1)), ← zpow_natCast q ((n + 1) * (m + 1)),
          ← zpow_add₀ hq, ← zpow_add₀ hq]
        exact congrArg (q ^ ·) (by push_cast; ring)
      rw [pow_succ (-1 : K) n]
      linear_combination -((-1 : K) ^ n * quantumBinomial q m (j + 1)) * h₁ -
        (-1 : K) ^ n * quantumBinomial q m j * h₂
    · have h₁ : q ^ ((n : ℤ) - 2 * n) * q ^ (n * (m + 1 + 1)) = q ^ (n * (m + 1)) := by
        rw [← zpow_natCast q (n * (m + 1 + 1)), ← zpow_natCast q (n * (m + 1)), ← zpow_add₀ hq]
        exact congrArg (q ^ ·) (by push_cast; ring)
      simp only [le_refl, ite_true, Nat.sub_self, quantumBinomial_zero_right, mul_one,
        show ¬n + 1 ≤ n by omega, ite_false]
      linear_combination -(-1 : K) ^ n * h₁
    · simp [show ¬n ≤ k by omega, show ¬n + 1 ≤ k by omega]

end TauCeti
