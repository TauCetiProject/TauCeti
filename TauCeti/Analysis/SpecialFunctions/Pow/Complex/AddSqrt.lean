/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Log.AddSqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Principal powers of `1 ± z / √(1 + z²)`

Pfaff's transformation at `−z²` gives the square of `w = z / √(1 + z²)`. When
`1 + z² ∈ slitPlane`, so is `1 − w²`, allowing the principal Gauss evaluations at `w²`.
Both `√(1 + z²) ± z` and `√(1 + z²)` have positive real part, so the principal powers
of `1 ± w` split into quotients without a branch correction.
-/

public section

namespace Complex

variable {z : ℂ}

/-- The fractional linear substitution at `−z²` as a square. -/
theorem neg_sq_div_neg_sq_sub_one (z : ℂ) :
    -z ^ 2 / (-z ^ 2 - 1) = (z / sqrt (1 + z ^ 2)) ^ 2 := by
  rw [div_pow, sq_sqrt, ← neg_add', neg_div_neg_eq, add_comm]

/-- The square substitution preserves the required slit-plane condition. -/
theorem one_sub_div_sqrt_sq_mem_slitPlane (hz : 1 + z ^ 2 ∈ slitPlane) :
    1 - (z / sqrt (1 + z ^ 2)) ^ 2 ∈ slitPlane := by
  rw [← neg_sq_div_neg_sq_sub_one]
  exact one_sub_div_sub_one_mem_slitPlane (by rwa [sub_neg_eq_add])

/-- For `1 + z² ∈ slitPlane`,
`(1 + z/√(1 + z²))^s = (√(1 + z²) + z)^s / √(1 + z²)^s`. -/
theorem one_add_div_sqrt_cpow (hz : 1 + z ^ 2 ∈ slitPlane) (s : ℂ) :
    (1 + z / sqrt (1 + z ^ 2)) ^ s = (sqrt (1 + z ^ 2) + z) ^ s / sqrt (1 + z ^ 2) ^ s := by
  have hS := (sqrt_re_pos_iff _).2 hz
  have h : 0 ≤ (sqrt (1 + z ^ 2) + z).re := by
    simpa only [add_comm z] using (add_sqrt_one_add_sq_re_pos hz).le
  rw [← TauCeti.div_cpow_of_re_nonneg_of_re_pos h hS, add_div,
    div_self (ne_zero_of_re_pos hS)]

/-- For `1 + z² ∈ slitPlane`,
`(1 − z/√(1 + z²))^s = (√(1 + z²) − z)^s / √(1 + z²)^s`. -/
theorem one_sub_div_sqrt_cpow (hz : 1 + z ^ 2 ∈ slitPlane) (s : ℂ) :
    (1 - z / sqrt (1 + z ^ 2)) ^ s = (sqrt (1 + z ^ 2) - z) ^ s / sqrt (1 + z ^ 2) ^ s := by
  simpa [neg_div, ← sub_eq_add_neg] using one_add_div_sqrt_cpow (z := -z) (by simpa using hz) s

end Complex
