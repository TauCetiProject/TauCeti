/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Geometric
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Real powers of factorial products

The product of the powers `s` of `i!` and `(n - i)!` is bounded by the power `s` of `n!`, up to
a geometric factor. The estimate holds for every real `s`, including negative exponents,
because the intervening binomial coefficient lies between `1` and `2 ^ n`. Likewise the power `s`
of `(n + 1)!` is bounded by the power `s` of `n!` up to a geometric factor, since
`1 ≤ n + 1 ≤ 2 ^ n`.
For `0 ≤ s`, we also prove two bounds:
* `((k + 1)!)^s (i!)^s ((n - i)!)^s ≤ (k!)^s (n!)^s` for `k ≤ i < n`.
* `(k!)^s ≤ (2^s)^k (m!)^s (N!)^s` for `k - m ≤ N`.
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

variable {s : ℝ}

/-- For `0 ≤ s` and `k ≤ i < n`, we have
`((k + 1)!)^s (i!)^s ((n - i)!)^s ≤ (k!)^s (n!)^s`. -/
theorem factorial_succ_rpow_mul_factorial_rpow_mul_factorial_rpow_le
    (hs : 0 ≤ s) {k i n : ℕ} (hki : k ≤ i) (hin : i < n) :
    ((k + 1)! : ℝ) ^ s * (i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s ≤ (k ! : ℝ) ^ s * (n ! : ℝ) ^ s := by
  have h := Nat.factorial_succ_mul_factorial_mul_factorial_le hki hin
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hs

/-- For `0 ≤ s` and `k - m ≤ N`, we have `(k!)^s ≤ (2^s)^k (m!)^s (N!)^s`. -/
theorem factorial_rpow_le_two_rpow_pow_mul_factorial_rpow_mul_factorial_rpow
    (hs : 0 ≤ s) {m k N : ℕ} (hN : k - m ≤ N) :
    (k ! : ℝ) ^ s ≤ (2 ^ s) ^ k * (m ! : ℝ) ^ s * (N ! : ℝ) ^ s := by
  have h := Nat.factorial_le_two_pow_mul_factorial_mul_factorial hN
  rw [Real.rpow_pow_comm zero_le_two, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hs

end Real
