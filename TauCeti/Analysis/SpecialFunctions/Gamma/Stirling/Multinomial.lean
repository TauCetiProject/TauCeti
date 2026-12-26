/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Log.Factorial

/-!
# An upper bound for the multinomial coefficients

A multinomial coefficient with `d` parts and total `n` is at most `C_d d ^ n / n ^ ((d - 1) / 2)`:
the largest point probability of the uniform multinomial distribution on `d` cells with `n` trials
is at most of order `n ^ (-(d - 1) / 2)`. This is the order of the central coefficient, so the
exponent is the right one.

## Main results

* `Stirling.div_exp_one_mul_card_pow_le_prod_factorial_sq`: for `n = ∑ i ∈ s, m i` and `d = #s`,
  `(n / (e d)) ^ (2 n + d) ≤ (∏ i ∈ s, (m i)!) ^ 2`.
* `Nat.multinomial_sq_le`: for `n = ∑ i ∈ s, m i ≠ 0` and `d = #s`,
  `multinomial s m ^ 2 ≤ e ^ 2 n (e d / n) ^ d (d ^ n) ^ 2`.
* `Nat.sum_piAntidiag_multinomial_sq_le`: for `n ≠ 0`, the sum of the squares of all multinomial
  coefficients with `d` parts and total `n` is at most `e √n (e d / n) ^ (d / 2) (d ^ n) ^ 2`.

The bound for a single factorial, `Stirling.add_half_div_exp_one_pow_le_factorial_sq`, is
Stirling's formula up to a constant, with `m` replaced by `m + 1/2` in the base and in the exponent.
In this form it is the exponential of a convex function of `m`, so the product of the factorials
`(m i)!` is bounded below by its value at the balanced real point `m i = n / d`, with no rounding
and no separate treatment of vanishing parts.
-/

public section

open Finset Real
open scoped Nat

namespace Stirling

/-- A lower bound for a product of factorials: with `d = #s` and `n = ∑ i ∈ s, m i`,
`(n / (e d)) ^ (2 n + d) ≤ (∏ i ∈ s, (m i)!) ^ 2`. -/
theorem div_exp_one_mul_card_pow_le_prod_factorial_sq {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) :
    ((∑ i ∈ s, m i : ℕ) / (exp 1 * #s) : ℝ) ^ (2 * ∑ i ∈ s, m i + #s) ≤
      (∏ i ∈ s, ((m i)! : ℝ)) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have he := exp_pos 1
  have hcard : (0 : ℝ) < #s := mod_cast hs.card_pos
  set n := ∑ i ∈ s, m i
  set d := #s
  have hsum : ∑ i ∈ s, (2 * m i + 1) = 2 * n + d := by
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one]
  have hconv := sum_div_card_pow_sum_le_prod_pow_self s fun i ↦ 2 * m i + 1
  rw [hsum] at hconv
  calc (n / (exp 1 * d) : ℝ) ^ (2 * n + d)
      ≤ ((2 * n + d : ℕ) / d / (2 * exp 1) : ℝ) ^ (2 * n + d) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith [mul_pos he (mul_pos hcard hcard)]
    _ ≤ (∏ i ∈ s, ((2 * m i + 1 : ℕ) : ℝ) ^ (2 * m i + 1)) / (2 * exp 1) ^ (2 * n + d) := by
        rw [div_pow]
        gcongr
    _ = ∏ i ∈ s, ((m i + 1 / 2) / exp 1) ^ (2 * m i + 1) := by
        rw [← hsum, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
        refine prod_congr rfl fun i _ ↦ ?_
        rw [← div_pow]
        congr 1
        push_cast
        field_simp
    _ ≤ (∏ i ∈ s, ((m i)! : ℝ)) ^ 2 := by
        rw [← prod_pow]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun i _ ↦ add_half_div_exp_one_pow_le_factorial_sq (m i)

end Stirling

/-- **An upper bound for the multinomial coefficients.** With `d = #s` parts and total
`n = ∑ i ∈ s, m i ≠ 0`, the ratio of the multinomial coefficient to `d ^ n`, which is a point
probability of the uniform multinomial distribution, satisfies
`(multinomial s m / d ^ n) ^ 2 ≤ e ^ 2 n (e d / n) ^ d`. -/
theorem Nat.multinomial_sq_le {ι : Type*} {s : Finset ι} {m : ι → ℕ} (hm : ∑ i ∈ s, m i ≠ 0) :
    (Nat.multinomial s m : ℝ) ^ 2 ≤
      exp 1 ^ 2 * (∑ i ∈ s, m i : ℕ) * (exp 1 * #s / (∑ i ∈ s, m i : ℕ)) ^ #s *
        ((#s : ℝ) ^ ∑ i ∈ s, m i) ^ 2 := by
  have hs : s.Nonempty := nonempty_of_sum_ne_zero hm
  set n := ∑ i ∈ s, m i
  set d := #s
  have hd0 : (0 : ℝ) < d := mod_cast hs.card_pos
  have hprod : (n / (exp 1 * d) : ℝ) ^ (2 * n + d) ≤ (∏ i ∈ s, ((m i)! : ℝ)) ^ 2 :=
    Stirling.div_exp_one_mul_card_pow_le_prod_factorial_sq s m
  have hfac : (n ! : ℝ) ^ 2 ≤ exp 1 ^ 2 * n * (n / exp 1) ^ (2 * n) :=
    (pow_le_pow_left₀ (by positivity) (TauCeti.factorial_le_exp_one_mul_sqrt_mul_pow hm) 2).trans_eq
      (by rw [mul_pow, mul_pow, sq_sqrt n.cast_nonneg, ← pow_mul, mul_comm n 2])
  have hspec : (∏ i ∈ s, ((m i)! : ℝ)) * Nat.multinomial s m = n ! := by
    exact_mod_cast Nat.multinomial_spec s m
  have hP : 0 < (n / (exp 1 * d) : ℝ) ^ (2 * n + d) := by positivity
  refine le_of_mul_le_mul_left ?_ hP
  calc (n / (exp 1 * d) : ℝ) ^ (2 * n + d) * (Nat.multinomial s m : ℝ) ^ 2
      ≤ (∏ i ∈ s, ((m i)! : ℝ)) ^ 2 * (Nat.multinomial s m : ℝ) ^ 2 := by gcongr
    _ = (n ! : ℝ) ^ 2 := by rw [← mul_pow, hspec]
    _ ≤ exp 1 ^ 2 * n * (n / exp 1) ^ (2 * n) := hfac
    _ = _ := by
        rw [pow_add]
        simp only [div_pow, mul_pow, ← pow_mul, mul_comm n 2]
        field_simp

/-- The sum of the squares of the multinomial coefficients with `d = #s` parts and total `n ≠ 0` is
at most the bound of `Nat.multinomial_sq_le` for the largest of them times their sum `d ^ n`:
`∑ₘ (multinomial s m / d ^ n) ^ 2 ≤ e √n (e d / n) ^ (d / 2)`. -/
theorem Nat.sum_piAntidiag_multinomial_sq_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {n : ℕ}
    (hn : n ≠ 0) :
    ((∑ m ∈ s.piAntidiag n, Nat.multinomial s m ^ 2 : ℕ) : ℝ) ≤
      exp 1 * √n * (exp 1 * #s / n) ^ (#s / 2 : ℝ) * ((#s : ℝ) ^ n) ^ 2 := by
  have hbound {m : ι → ℕ} (hm : m ∈ s.piAntidiag n) : (Nat.multinomial s m : ℝ) ≤
      exp 1 * √n * (exp 1 * #s / n) ^ (#s / 2 : ℝ) * (#s : ℝ) ^ n := by
    have hsum : ∑ i ∈ s, m i = n := (mem_piAntidiag.1 hm).1
    have h := Nat.multinomial_sq_le (s := s) (m := m) (by rwa [hsum])
    rw [hsum] at h
    refine le_of_sq_le_sq (h.trans_eq ?_) (by positivity)
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt n.cast_nonneg, ← rpow_mul_natCast (by positivity),
      Nat.cast_ofNat, div_mul_cancel₀ _ (two_ne_zero (α := ℝ)), rpow_natCast]
  have hsum : ∑ m ∈ s.piAntidiag n, (Nat.multinomial s m : ℝ) = (#s : ℝ) ^ n := by
    simpa using (sum_pow_eq_sum_piAntidiag s (fun _ ↦ (1 : ℝ)) n).symm
  push_cast
  calc ∑ m ∈ s.piAntidiag n, (Nat.multinomial s m : ℝ) ^ 2
      ≤ ∑ m ∈ s.piAntidiag n,
          exp 1 * √n * (exp 1 * #s / n) ^ (#s / 2 : ℝ) * (#s : ℝ) ^ n * Nat.multinomial s m := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [sq]
        gcongr
        exact hbound hm
    _ = _ := by rw [← mul_sum, hsum]; ring
