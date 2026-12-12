/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Pochhammer
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Krawtchouk polynomials

The Krawtchouk polynomial `K_s(x; p, N) = F(-s, -x; -N; 1/p)` is the terminating sum
`Σ_{k ≤ s} (-s)_k (-x)_k / ((-N)_k k!) p^{-k}` (DLMF 18.20.6).
The definition is total, with vanishing denominators interpreted using division by zero.
Its classical parameter range is `s ≤ N` and `p ≠ 0`.

## Main definitions

* `TauCeti.krawtchoukPolynomial N s p x`: the real-parameter Krawtchouk polynomial.
  This differs from the integer-valued coding-theory normalization `TauCeti.krawtchouk`.

## Main results

* `TauCeti.krawtchoukPolynomial_zero`, `TauCeti.krawtchoukPolynomial_one`: degrees zero and one.
* `TauCeti.krawtchoukPolynomial_zero_right`: normalization at `x = 0`.
* `TauCeti.krawtchoukPolynomial_comm`: `K_s(x) = K_x(s)` for natural `s`, `x`.
* `TauCeti.choose_mul_krawtchoukPolynomial`: for `s ≤ N`,
  `C(N, x) K_s(x) = Σ_{l + r = x} C(s, l) (1 - 1/p)^l C(N - s, r)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.8.1, pp. 346–348.
* *NIST Digital Library of Mathematical Functions*, equation 18.20.6,
  <https://dlmf.nist.gov/18.20>.
-/

public section

open Finset Polynomial
open scoped Nat Real

namespace TauCeti

/-- The Krawtchouk polynomial `K_s(x; p, N) = Σ_{k ≤ s} (-s)_k (-x)_k / ((-N)_k k!) p^{-k}`
(DLMF 18.20.6), as a function of `x`. The theorems use it for `s ≤ N` and `p ≠ 0`. -/
noncomputable def krawtchoukPolynomial (N s : ℕ) (p x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (s + 1),
    (ascPochhammer ℝ k).eval (-(s : ℝ)) * (ascPochhammer ℝ k).eval (-x) /
      ((ascPochhammer ℝ k).eval (-(N : ℝ)) * k.factorial) * (p⁻¹) ^ k

/-- The defining terminating sum of `krawtchoukPolynomial`. -/
theorem krawtchoukPolynomial_def (N s : ℕ) (p x : ℝ) :
    krawtchoukPolynomial N s p x = ∑ k ∈ Finset.range (s + 1),
      (ascPochhammer ℝ k).eval (-(s : ℝ)) * (ascPochhammer ℝ k).eval (-x) /
        ((ascPochhammer ℝ k).eval (-(N : ℝ)) * k.factorial) * (p⁻¹) ^ k :=
  (rfl)

/-- `K_0(x) = 1`. -/
@[simp]
theorem krawtchoukPolynomial_zero (N : ℕ) (p x : ℝ) : krawtchoukPolynomial N 0 p x = 1 := by
  simp [krawtchoukPolynomial_def]

/-- `K_1(x; p, N) = 1 - x / (N p)`, including the totalized cases `N = 0` and `p = 0`. -/
@[simp]
theorem krawtchoukPolynomial_one (N : ℕ) (p x : ℝ) :
    krawtchoukPolynomial N 1 p x = 1 - x / (N * p) := by
  simp [krawtchoukPolynomial_def, sum_range_succ, div_mul_eq_div_mul_one_div]
  ring

/-- The normalization at zero is `K_s(0; p, N) = 1`. -/
@[simp]
theorem krawtchoukPolynomial_zero_right (N s : ℕ) (p : ℝ) : krawtchoukPolynomial N s p 0 = 1 := by
  rw [krawtchoukPolynomial_def, sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- At a natural number `x`, the terms of the sum for `K_s(x)` with `k > x` vanish, so the sum may
be taken over any range containing `0, …, min s x`. -/
private theorem krawtchoukPolynomial_eq_sum_range (N s x : ℕ) (p : ℝ) {m : ℕ} (hs : s ≤ m) :
    krawtchoukPolynomial N s p x = ∑ k ∈ Finset.range (m + 1),
      (ascPochhammer ℝ k).eval (-(s : ℝ)) * (ascPochhammer ℝ k).eval (-(x : ℝ)) /
        ((ascPochhammer ℝ k).eval (-(N : ℝ)) * k.factorial) * (p⁻¹) ^ k := by
  rw [krawtchoukPolynomial_def]
  refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk ↦ ?_
  rw [mem_range, not_lt] at hk
  rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_div, zero_mul]

/-- **Symmetry.** For natural `s` and `x`, `K_s(x; p, N) = K_x(s; p, N)`. -/
theorem krawtchoukPolynomial_comm (N s x : ℕ) (p : ℝ) :
    krawtchoukPolynomial N s p x = krawtchoukPolynomial N x p s := by
  rw [krawtchoukPolynomial_eq_sum_range N s x p (le_max_left s x),
    krawtchoukPolynomial_eq_sum_range N x s p (le_max_right s x)]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- **The Krawtchouk polynomial as a coefficient.** For `s ≤ N`, `C(N, x) K_s(x; p, N)` is the
coefficient of `t^x` in `(1 + (1 - 1/p) t)^s (1 + t)^{N - s}`:
`C(N, x) K_s(x) = Σ_{l + r = x} C(s, l) (1 - 1/p)^l C(N - s, r)`. -/
theorem choose_mul_krawtchoukPolynomial (N s x : ℕ) (hs : s ≤ N) (p : ℝ) :
    (N.choose x : ℝ) * krawtchoukPolynomial N s p x =
      ∑ lr ∈ antidiagonal x,
        (s.choose lr.1 : ℝ) * (1 - p⁻¹) ^ lr.1 * ((N - s).choose lr.2 : ℝ) := by
  have hcoeff : ((C (1 - p⁻¹) * X + 1) ^ s * (X + 1) ^ (N - s)).coeff x = ∑ lr ∈ antidiagonal x,
      (s.choose lr.1 : ℝ) * (1 - p⁻¹) ^ lr.1 * ((N - s).choose lr.2 : ℝ) := by
    rw [coeff_mul, show (C (1 - p⁻¹) * X + 1) ^ s = ((X + 1) ^ s).comp (C (1 - p⁻¹) * X) by
      simp only [pow_comp, add_comp, X_comp, one_comp]]
    refine sum_congr rfl fun lr _ ↦ ?_
    rw [comp_C_mul_X_coeff, coeff_X_add_one_pow, coeff_X_add_one_pow]
  rw [← hcoeff]
  -- Expand `(1 + (1 - u) t)^s = ((1 + t) - u t)^s` by the binomial theorem in `-u t`.
  have hQ : (C (1 - p⁻¹) * X + 1) ^ s * (X + 1) ^ (N - s) =
      ∑ j ∈ range (s + 1), C ((s.choose j : ℝ) * (-p⁻¹) ^ j) * (X ^ j * (X + 1) ^ (N - j)) := by
    rw [show C (1 - p⁻¹) * X + 1 = C (-p⁻¹) * X + (X + 1) by simp only [C_sub, C_1, C_neg]; ring,
      add_pow, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show N - j = (s - j) + (N - s) by omega, pow_add, mul_pow, ← C_pow, C_mul, ← C_eq_natCast]
    ring
  rw [hQ, finsetSum_coeff, krawtchoukPolynomial_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [coeff_C_mul, coeff_X_pow_mul', coeff_X_add_one_pow]
  split_ifs with hjx
  · have hN : (N.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have hmul : (N.choose x * x.choose j : ℝ) = N.choose j * (N - j).choose (x - j) := by
      exact_mod_cast Nat.choose_mul (n := N) (k := x) hjx
    rw [ascPochhammer_eval_neg_natCast, ascPochhammer_eval_neg_natCast,
      ascPochhammer_eval_neg_natCast, neg_pow p⁻¹]
    field_simp
    linear_combination (s.choose j : ℝ) * p⁻¹ ^ j * hmul
  · rw [ascPochhammer_eval_neg_natCast_of_lt (n := j) (k := x) (by omega)]
    simp

/-- The coefficient sum of `TauCeti.choose_mul_krawtchoukPolynomial` at row `k + n`, column `k` and
`N = k + e`, reindexed by `l = k - t` and extended to the range `t ≤ k + e`. -/
theorem sum_antidiagonal_choose_mul_pow {R : Type*} [CommSemiring R] (k n e : ℕ) (a : R) :
    ∑ lr ∈ antidiagonal (k + n), (k.choose lr.1 : R) * a ^ lr.1 * (e.choose lr.2 : R) =
      ∑ t ∈ range (k + e + 1), (k.choose t * e.choose (t + n) : ℕ) * a ^ (k - t) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ k + n + 1)) fun l _ hl ↦ by
      rw [mem_range, not_lt] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul],
    ← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ k + e + 1)) fun t _ ht ↦ by
      rw [mem_range, not_lt] at ht
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero, zero_mul],
    ← sum_range_reflect]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht : t ≤ k := Nat.lt_succ_iff.1 (mem_range.1 ht)
  rw [show k + 1 - 1 - t = k - t by omega, show k + n - (k - t) = t + n by omega,
    Nat.choose_symm ht]
  push_cast
  ring

end TauCeti
