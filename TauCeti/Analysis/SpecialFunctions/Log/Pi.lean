/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The logarithm of `π`

* `Real.log_pi_pos`: `log π` is positive, since `π ≥ 2 > 1`.
* `Real.two_div_pi_mul_log_four_mul_div_pi_le_log`: `(2 / π) * log (4 * x / π) ≤ log x` for
  `2 ≤ x`.
-/

public section

namespace Real

/-- `log π` is positive. -/
theorem log_pi_pos : 0 < log π := log_pos (by linarith [two_le_pi])

/-- For `2 ≤ x`, `(2 / π) * log (4 * x / π) ≤ log x`. -/
theorem two_div_pi_mul_log_four_mul_div_pi_le_log {x : ℝ} (hx : 2 ≤ x) :
    2 / π * log (4 * x / π) ≤ log x := by
  have hxpos : 0 < x := by linarith
  have hmul : (4 * x / π : ℝ) = x * (4 / π) := by ring
  have hlog_eq : log (4 * x / π) = log x + log (4 / π) := by
    rw [hmul, log_mul hxpos.ne' (by positivity)]
  have hlogx : 0.693 < log x :=
    ((by norm_num : (0.693 : ℝ) < 0.6931471803).trans log_two_gt_d9).trans_le
      (log_le_log (by norm_num) hx)
  have hlog_pi : log (4 / π) ≤ 4 / π - 1 :=
    log_le_sub_one_of_pos (div_pos (by norm_num) pi_pos)
  have hpi_gt : 3.1415 < π := pi_gt_d4
  have h4pi : 4 / π ≤ 4 / 3.1415 := by gcongr
  have h1 : 2 * log (4 / π) ≤ (π - 2) * log x := by
    have h1b : (π - 2) * 0.693 ≤ (π - 2) * log x :=
      mul_le_mul_of_nonneg_left hlogx.le (by linarith)
    linarith
  rw [hlog_eq, div_mul_eq_mul_div, div_le_iff₀ pi_pos]
  linarith

end Real
