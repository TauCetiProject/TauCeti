/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.Data.Nat.Choose.Bounds

/-!
# Exponential series with coefficients

Estimates and identities for the terms `tⁿ / n!` of the exponential series. If `∑ rⁿ / n! aₙ`
converges, then the series with shifted coefficients `∑ sⁿ / n! aₙ₊ₖ` converges for `|s| < |r|`:
the shift costs a factor `(n + k)! / n!`, which the smaller radius absorbs. The terms of degree `N`
in the product of the series at `-t` and at `t` cancel for `N ≠ 0`.

## Main results

* `TauCeti.pow_div_factorial_le_mul_add_pow_div_factorial`: for `0 ≤ s` and `0 < d`, the term
  `sᵐ / m!` is at most `k! / dᵏ` times `(s + d)ᵐ⁺ᵏ / (m + k)!`.
* `Summable.pow_div_factorial_mul_comp_add`: shifting the coefficients of a convergent exponential
  series keeps convergence at every smaller radius.
* `TauCeti.sum_antidiagonal_neg_one_pow_mul`: the degree `N` part of `exp (-t) exp t`.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

/-- For `0 ≤ s` and `0 < d`, the term `sᵐ / m!` of the exponential series is at most `k! / dᵏ` times
the term `(s + d)ᵐ⁺ᵏ / (m + k)!`, whose index is larger by `k` and whose base is larger by `d`. -/
theorem pow_div_factorial_le_mul_add_pow_div_factorial {K : Type*} [Semifield K]
    [LinearOrder K] [IsStrictOrderedRing K] {s d : K} (hs : 0 ≤ s) (hd : 0 < d) (m k : ℕ) :
    s ^ m / m ! ≤ k ! / d ^ k * ((s + d) ^ (m + k) / (m + k)!) := by
  have hle := choose_mul_pow_mul_pow_le_add_pow hs hd.le m k
  rw [Nat.cast_add_choose K] at hle
  calc s ^ m / m !
      = k ! / d ^ k * ((m + k)! / (m ! * k !) * s ^ m * d ^ k / (m + k)!) := by field_simp
    _ ≤ k ! / d ^ k * ((s + d) ^ (m + k) / (m + k)!) := by gcongr

/-- The degree `N` part of `exp (-t) exp t`. -/
theorem sum_antidiagonal_neg_one_pow_mul {K : Type*} [Field K] [CharZero K] (t : K) (N : ℕ) :
    ∑ p ∈ antidiagonal N, (-1) ^ p.1 * (t ^ p.1 / p.1 !) * (t ^ p.2 / p.2 !) =
      if N = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff N) (PowerSeries.exp_mul_exp_eq_exp_add (-t) t)
  rw [neg_add_cancel, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one,
    PowerSeries.coeff_one, PowerSeries.coeff_mul] at h
  rw [← h]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
  rw [neg_pow]
  ring

end TauCeti

/-- If `∑ rⁿ / n! aₙ` converges, then `∑ sⁿ / n! aₙ₊ₖ` converges for `|s| < |r|` and every `k`. -/
theorem Summable.pow_div_factorial_mul_comp_add {a : ℕ → ℝ} {r s : ℝ}
    (h : Summable fun n ↦ r ^ n / n ! * a n) (hsr : |s| < |r|) (k : ℕ) :
    Summable fun n ↦ s ^ n / n ! * a (n + k) := by
  refine Summable.of_norm_bounded
    (((summable_nat_add_iff k).2 h.abs).mul_left (k ! / (|r| - |s|) ^ k)) fun n ↦ ?_
  have hle := TauCeti.pow_div_factorial_le_mul_add_pow_div_factorial (abs_nonneg s)
    (sub_pos.2 hsr) n k
  rw [add_sub_cancel] at hle
  calc ‖s ^ n / n ! * a (n + k)‖
      = |s| ^ n / n ! * |a (n + k)| := by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    _ ≤ k ! / (|r| - |s|) ^ k * (|r| ^ (n + k) / (n + k)!) * |a (n + k)| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = k ! / (|r| - |s|) ^ k * |r ^ (n + k) / (n + k)! * a (n + k)| := by
        rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
