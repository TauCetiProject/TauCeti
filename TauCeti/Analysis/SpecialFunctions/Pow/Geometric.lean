/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric factors in real powers

A power of a base between `1` and `2 ^ n` is bounded geometrically in `n`, for every real
exponent. A power of `c n / k` with exponent `n / k` splits into a geometric factor and a
power of `n ^ n`. These estimates compare factorial and Gamma growth with geometric bounds.

Conversely, discrete geometric decay `aⁿ` with `0 < a ≤ 1` gives continuous exponential decay:
`aⁿ ≤ a⁻¹ e^(s log a)` for every real `s ≤ n + 1`.
-/

public section

namespace Real

/-- A real number between `1` and `2 ^ n`, raised to a real power `t`, is at most
`(2 ^ |t|) ^ n`. -/
theorem rpow_le_two_rpow_abs_pow {c : ℝ} {n : ℕ} (h₁ : 1 ≤ c) (h₂ : c ≤ 2 ^ n) (t : ℝ) :
    c ^ t ≤ ((2 : ℝ) ^ |t|) ^ n := by
  calc c ^ t ≤ c ^ |t| := Real.rpow_le_rpow_of_exponent_le h₁ (le_abs_self t)
    _ ≤ ((2 : ℝ) ^ n) ^ |t| := Real.rpow_le_rpow (by linarith) h₂ (abs_nonneg t)
    _ = ((2 : ℝ) ^ |t|) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- The power `n / k` of `c n / k`, split into a geometric factor and a power of `n ^ n`. -/
theorem mul_natCast_div_rpow {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (n : ℕ) :
    (c * (n / k)) ^ ((n : ℝ) / k) = ((c / k) ^ (1 / k)) ^ n * ((n : ℝ) ^ n) ^ (1 / k) := by
  have h : c * (n / k) = c / k * n := by ring
  rw [h, mul_rpow (by positivity) (Nat.cast_nonneg n)]
  congr 1
  · rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    ring
  · rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring

/-- Discrete decay gives continuous decay: `aⁿ ≤ a⁻¹ e^(s log a)` for `0 < a ≤ 1` and a real
`s ≤ n + 1`. -/
theorem pow_le_inv_mul_exp_log_mul {a s : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {n : ℕ}
    (hs : s ≤ n + 1) : a ^ n ≤ a⁻¹ * exp (log a * s) := by
  rw [← rpow_def_of_pos ha0, ← div_eq_inv_mul, le_div_iff₀ ha0, ← pow_succ, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge ha0 ha1 (by push_cast; exact hs)

end Real
