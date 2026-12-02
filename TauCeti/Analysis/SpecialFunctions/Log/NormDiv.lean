/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quotient bounds under logarithmic growth

A logarithmic bound on the numerator yields a uniform bound after division by a
sufficiently large denominator.
-/

public section

namespace TauCeti

/-- For a denominator of norm at least one, the logarithmic bound with argument
`q * (‖z‖ + 2)` bounds the quotient by `3 * |C| * |q|`, provided the argument has
absolute value at least one or `q = 0`. -/
theorem norm_div_le_of_norm_le_log_mul_add_two {𝕜 : Type*} [NormedDivisionRing 𝕜]
    {w z : 𝕜} {C q : ℝ} (h : ‖w‖ ≤ C * Real.log (q * (‖z‖ + 2)))
    (hz : 1 ≤ ‖z‖) (hqz : |q|⁻¹ ≤ ‖z‖ + 2) : ‖w / z‖ ≤ 3 * |C| * |q| := by
  by_cases hq : q = 0
  · have hw : w = 0 := by simpa [hq] using h
    simp [hw, hq]
  have harg : 1 ≤ |q| * (‖z‖ + 2) := by
    simpa only [mul_comm |q|] using (inv_le_iff_one_le_mul₀ (abs_pos.mpr hq)).mp hqz
  have hlog : Real.log (q * (‖z‖ + 2)) = Real.log (|q| * (‖z‖ + 2)) := by
    rw [← Real.log_abs (q * _), abs_mul, abs_of_pos (by positivity : 0 < ‖z‖ + 2)]
  rw [norm_div, div_le_iff₀ (zero_lt_one.trans_le hz)]
  calc
    ‖w‖ ≤ C * Real.log (q * (‖z‖ + 2)) := h
    _ ≤ |C| * Real.log (|q| * (‖z‖ + 2)) := by
      rw [hlog]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg harg)
    _ ≤ |C| * (|q| * (‖z‖ + 2)) := by gcongr; exact Real.log_le_self (by positivity)
    _ ≤ |C| * (|q| * (3 * ‖z‖)) := by gcongr; linarith
    _ = 3 * |C| * |q| * ‖z‖ := by ring

end TauCeti
