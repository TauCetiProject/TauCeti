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
theorem mul_natCast_div_rpow {c k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (n : ℕ) :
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

end Real
