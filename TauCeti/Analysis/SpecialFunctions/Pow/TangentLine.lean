/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The tangent-line inequality for nonpositive real powers

For `p ≤ 0` the function `u ↦ u ^ p` is convex on `(0, ∞)`, so it lies above its tangent lines
(`Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow_of_nonpos`). The cases `1 ≤ p` and `0 ≤ p ≤ 1` are
`Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow` and
`Real.rpow_le_rpow_add_mul_rpow_sub_one_mul_sub`.
-/

public section

namespace Real

/-- **The tangent-line inequality for nonpositive real powers.** For `p ≤ 0`, `u > 0`
and `v > 0`, `u ↦ u ^ p` lies above its tangent line at `v`. For `v = 0` the statement holds because
`0 ^ p = 0` for `p < 0`. -/
theorem rpow_add_mul_rpow_sub_one_mul_sub_le_rpow_of_nonpos {p u v : ℝ} (hp : p ≤ 0) (hu : 0 < u)
    (hv : 0 ≤ v) : v ^ p + p * v ^ (p - 1) * (u - v) ≤ u ^ p := by
  rcases hv.eq_or_lt with rfl | hv
  · rcases hp.eq_or_lt with rfl | hp
    · simp
    · rw [zero_rpow hp.ne, zero_rpow (by linarith)]
      simpa using rpow_nonneg hu.le p
  have hlog : p * (u / v - 1) ≤ log (u / v) * p := by
    rw [mul_comm]
    exact mul_le_mul_of_nonpos_right (log_le_sub_one_of_pos (div_pos hu hv)) hp
  have hbern : 1 + p * (u / v - 1) ≤ (u / v) ^ p := by
    rw [rpow_def_of_pos (div_pos hu hv)]
    linarith [add_one_le_exp (log (u / v) * p)]
  rw [div_rpow hu.le hv.le, le_div_iff₀ (rpow_pos_of_pos hv p)] at hbern
  rw [rpow_sub_one hv.ne']
  calc v ^ p + p * (v ^ p / v) * (u - v) = (1 + p * (u / v - 1)) * v ^ p := by field_simp
    _ ≤ u ^ p := hbern

end Real
