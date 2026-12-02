/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.NumberTheory.Mertens.Basic

/-!
# An explicit bound for the prime Euler product `∏_{p ≤ x} (1 + 1 / p)`

For real `x ≥ 10 ^ 8`, `∏_{p ≤ x} (1 + 1 / p) ≤ 2 log x`. The bound follows from an upper bound
`∑_{p ≤ x} 1 / p ≤ log log x + log 2` for the reciprocal-prime sum, since
`1 + 1 / p ≤ exp (1 / p)`.

For `x ≥ exp 50` the reciprocal-prime bound is proved here, without any further input, from
Mertens's second theorem with its explicit error `2 (log 4 + 4) / log x` and the bound
`B ≤ γ + 1 / 2 - log 2` for the Meissel–Mertens constant `B`. On the finite range
`10 ^ 8 ≤ x < exp 10000` the bound comes from the published computation of Rosser and Schoenfeld,
which is recorded as the proposition `TauCeti.PrimeProductFiniteInput` and carried as an explicit
hypothesis. It is not proved here.

## Main definitions

* `TauCeti.PrimeProductFiniteInput`: the reciprocal-prime bound
  `∑_{p ≤ x} 1 / p ≤ log log x + 0.27 + 5 / log x` for every real `10 ^ 8 ≤ x < exp 10000`.

## Main results

* `TauCeti.primeProductFiniteInput_iff`: the defining condition of `PrimeProductFiniteInput`.
* `TauCeti.prod_one_add_inv_prime_le_of_sum_le`: `∏_{p ≤ x} (1 + 1 / p) ≤ 2 log x` whenever
  `x > 1` and `∑_{p ≤ x} 1 / p ≤ log log x + log 2`.
* `TauCeti.sum_primesLE_one_div_le_log_log_add_log_two`: for `x ≥ exp 50`,
  `∑_{p ≤ x} 1 / p ≤ log log x + log 2`.
* `TauCeti.prod_one_add_inv_prime_le`: under `PrimeProductFiniteInput`, for real `x ≥ 10 ^ 8`,
  `∏_{p ≤ x} (1 + 1 / p) ≤ 2 log x`.

## Proof route

The bound on the range `x ≥ exp 10000` is derived from Mertens's second theorem with an explicit
constant (`TauCeti.LFunctions.abs_sum_primesLE_one_div_sub_log_log_sub_mertensConstant_le`),
rather than from Rosser and Schoenfeld's Theorem 5 and their zero-free-region estimates.

## References

* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6 (1962), 64–94, Theorem 5, (3.17), and Theorem 8, (3.29).
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapter I.1,
  Theorem 9.
-/

public section

open Finset Real

namespace TauCeti

/-- **The finite reciprocal-prime input of Rosser and Schoenfeld.** For every real
`10 ^ 8 ≤ x < exp 10000`, `∑_{p ≤ x} 1 / p ≤ log log x + 0.27 + 5 / log x`, the sum running over
the primes in `Nat.primesLE ⌊x⌋₊`.

This records a published computation (Rosser and Schoenfeld, 1962, Theorem 5, (3.17), whose upper
bound `∑_{p ≤ x} 1 / p < log log x + B + 1 / (2 log² x)` with `B = 0.2614…` implies this one). It
is a hypothesis of the theorems that use it, and is not proved here. -/
def PrimeProductFiniteInput : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ 8 ≤ x → x < Real.exp 10000 →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + 0.27 + 5 / Real.log x

/-- `PrimeProductFiniteInput` holds if and only if
`∑_{p ≤ x} 1 / p ≤ log log x + 0.27 + 5 / log x` for every real `10 ^ 8 ≤ x < exp 10000`, the sum
running over the primes in `Nat.primesLE ⌊x⌋₊`. -/
theorem primeProductFiniteInput_iff :
    PrimeProductFiniteInput ↔ ∀ x : ℝ, (10 : ℝ) ^ 8 ≤ x → x < Real.exp 10000 →
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + 0.27 + 5 / Real.log x :=
  Iff.rfl

/-- If `x > 1` and `∑_{p ≤ x} 1 / p ≤ log log x + log 2`, then `∏_{p ≤ x} (1 + 1 / p) ≤ 2 log x`,
the sum and product running over the primes in `Nat.primesLE ⌊x⌋₊`. -/
theorem prod_one_add_inv_prime_le_of_sum_le {x : ℝ} (hx : 1 < x)
    (h : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + Real.log 2) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + (1 : ℝ) / p) ≤ 2 * Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  calc ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + (1 : ℝ) / p)
      ≤ Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) :=
        Real.prod_one_add_le_exp_sum _ fun p ↦ by positivity
    _ ≤ Real.exp (Real.log (Real.log x) + Real.log 2) := Real.exp_le_exp.2 h
    _ = 2 * Real.log x := by
        rw [Real.exp_add, Real.exp_log hlog, Real.exp_log two_pos, mul_comm]

/-- For real `x ≥ exp 50`, `∑_{p ≤ x} 1 / p ≤ log log x + log 2`, the sum running over the primes
in `Nat.primesLE ⌊x⌋₊`. -/
theorem sum_primesLE_one_div_le_log_log_add_log_two {x : ℝ} (hx : Real.exp 50 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + Real.log 2 := by
  have hx0 : 0 < x := (Real.exp_pos 50).trans_le hx
  have hlog : 50 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have htwo : 2 ≤ x := by
    have h50 : (2 : ℝ) ≤ Real.exp 50 := by
      linarith [Real.add_one_le_exp (50 : ℝ)]
    exact h50.trans hx
  -- Mertens's second theorem with its explicit error, and `B ≤ γ + 1 / 2 - log 2`.
  have hM := LFunctions.abs_sum_primesLE_one_div_sub_log_log_sub_mertensConstant_le htwo
  rw [mertensConstant_rat] at hM
  have hB := meisselMertensConstant_le_add_half_sub_log_two
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  -- The error term is at most `(4 log 2 + 8) / 50`.
  have herr : 2 * (Real.log 4 + 4) / Real.log x ≤ (4 * Real.log 2 + 8) / 50 := by
    rw [Real.log_four_eq]
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog |>.trans_eq
    ring
  have hupper := (abs_le.1 hM).2
  linarith

/-- **The explicit prime Euler-product bound.** Assume `PrimeProductFiniteInput`. For real
`x ≥ 10 ^ 8`, `∏_{p ≤ x} (1 + 1 / p) ≤ 2 log x`, the product running over the primes in
`Nat.primesLE ⌊x⌋₊`. -/
theorem prod_one_add_inv_prime_le (h : PrimeProductFiniteInput) {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + (1 : ℝ) / p) ≤ 2 * Real.log x := by
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) hx
  refine prod_one_add_inv_prime_le_of_sum_le hx1 ?_
  rcases lt_or_ge x (Real.exp 10000) with hsmall | hbig
  · -- On the finite range, `log x > 18` because `exp 18 < 10 ^ 8`.
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp18 : Real.exp 18 < 10 ^ 8 :=
      calc Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_natCast_mul]; norm_num
        _ < 2.7182818286 ^ 18 := by gcongr
        _ < 10 ^ 8 := by norm_num
    have hlog : 18 < Real.log x :=
      (Real.lt_log_iff_exp_lt (by linarith)).2 (hexp18.trans_le hx)
    have hfive : 5 / Real.log x ≤ 5 / 18 := by gcongr
    have hl2 := Real.log_two_gt_d9
    linarith [primeProductFiniteInput_iff.1 h x hx hsmall]
  · exact sum_primesLE_one_div_le_log_log_add_log_two
      ((Real.exp_le_exp.2 (by norm_num)).trans hbig)

end TauCeti
