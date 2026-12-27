/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Geometric
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Real powers of factorial products

The product of the powers `s` of `i!` and `(n - i)!` is bounded by the power `s` of `n!`, up to
a geometric factor. The estimate holds for every real `s`, including negative exponents,
because the intervening binomial coefficient lies between `1` and `2 ^ n`. Likewise the power `s`
of `(n + 1)!` is bounded by the power `s` of `n!` up to a geometric factor, since
`1 ≤ n + 1 ≤ 2 ^ n`.
-/

public section

open scoped Nat

namespace Real

/-- For `i ≤ n`, the product of the powers `s` of `i !` and `(n - i)!` is at most
`(2 ^ |s|) ^ n` times the power `s` of `n !`. -/
theorem factorial_rpow_mul_factorial_rpow_le {i n : ℕ} (hi : i ≤ n) (s : ℝ) :
    (i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s := by
  have hc₁ : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi
  have hc₂ : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
  have hn : (n ! : ℝ) = n.choose i * (i ! * (n - i)!) := by
    rw [← mul_assoc]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  have h := Real.rpow_le_two_rpow_abs_pow hc₁ hc₂ (-s)
  rw [abs_neg, Real.rpow_neg (by positivity)] at h
  rw [hn, Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity), ← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  have hpos : (0 : ℝ) < (n.choose i : ℝ) ^ s := by positivity
  calc (1 : ℝ) = ((n.choose i : ℝ) ^ s)⁻¹ * (n.choose i : ℝ) ^ s := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ ((2 : ℝ) ^ |s|) ^ n * (n.choose i : ℝ) ^ s := by gcongr

/-- The power `s` of `(n + 1)!` is at most `(2 ^ |s|) ^ n` times the power `s` of `n !`, for
every real `s`. -/
theorem factorial_succ_rpow_le (n : ℕ) (s : ℝ) :
    ((n + 1)! : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s := by
  have hn : ((n + 1 : ℕ) : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n :=
    rpow_le_two_rpow_abs_pow (by exact_mod_cast Nat.succ_pos n)
      (by exact_mod_cast n.lt_two_pow_self) s
  rw [Nat.factorial_succ, Nat.cast_mul, mul_rpow (by positivity) (by positivity)]
  gcongr

end Real
