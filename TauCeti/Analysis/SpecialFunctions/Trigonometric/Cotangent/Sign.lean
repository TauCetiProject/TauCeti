/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sign, monotonicity and size of the real cotangent

On `(0, π)` the sine is positive, so the cotangent `cos x / sin x` has the sign of the cosine: it
is positive on `(0, π/2)` (`Real.cot_pos_iff_of_mem_Ioo`) and negative on `(π/2, π)`
(`Real.cot_neg_iff_of_mem_Ioo`). Moreover `Real.cot` is strictly decreasing on `(0, π)`
(`Real.strictAntiOn_cot`), and `2 ≤ cot u + cot v` for positive `u, v` with `u + v ≤ π / 2`
(`Real.two_le_cot_add_cot`). In particular `0 < cot 1 < 1` (`Real.cot_one_pos`,
`Real.cot_one_lt_one`), since `π/4 < 1 < π/2`. At `π/3` the cotangent is `√3/3`
(`Real.cot_pi_div_three`), the counterpart of Mathlib's `Real.tan_pi_div_three`.

Jordan's inequality `sin x ≥ 2x/π` on `[0, π/2]` bounds the cotangent near its pole:
`|cot (π t)| ≤ (2 |t|)⁻¹` for `|t| ≤ 1/2` (`Real.abs_cot_pi_mul_le`), with the junk value
`cot 0 = 0 = (2 · 0)⁻¹` at `t = 0`.
-/

public section

open Set

namespace Real

/-- On `(0, π)`, `cot x > 0` iff `x < π/2`. -/
theorem cot_pos_iff_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < cot x ↔ x < π / 2 := by
  rw [cot_eq_cos_div_sin, div_pos_iff_of_pos_right (sin_pos_of_mem_Ioo hx)]
  refine ⟨fun h ↦ not_le.1 fun hx' ↦ (cos_nonpos_of_pi_div_two_le_of_le hx' ?_).not_gt h,
    fun h ↦ cos_pos_of_mem_Ioo ⟨by linarith [hx.1], h⟩⟩
  linarith [hx.2, pi_pos]

/-- On `(0, π)`, `cot x < 0` iff `π/2 < x`. -/
theorem cot_neg_iff_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 π) : cot x < 0 ↔ π / 2 < x := by
  rw [cot_eq_cos_div_sin, div_lt_iff₀ (sin_pos_of_mem_Ioo hx), zero_mul]
  refine ⟨fun h ↦ not_le.1 fun hx' ↦ (cos_nonneg_of_mem_Icc ⟨?_, hx'⟩).not_gt h,
    fun h ↦ cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hx.2, pi_pos])⟩
  linarith [hx.1, pi_pos]

/-- `cot 1 > 0`, since `1 < π/2`. -/
theorem cot_one_pos : 0 < cot 1 :=
  (cot_pos_iff_of_mem_Ioo ⟨one_pos, by linarith [two_le_pi]⟩).2 (by linarith [pi_gt_three])

/-- `cot 1 < 1`, since `π/4 < 1`. -/
theorem cot_one_lt_one : cot 1 < 1 := by
  rw [cot_eq_cos_div_sin, div_lt_one (sin_pos_of_pos_of_lt_pi one_pos (by linarith [two_le_pi])),
    ← sin_pi_div_two_sub]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [two_le_pi]) (by linarith [two_le_pi])
    (by linarith [pi_lt_four])

/-- `cot (π/3) = √3/3`, the counterpart of Mathlib's `Real.tan_pi_div_three`. -/
@[simp]
theorem cot_pi_div_three : cot (π / 3) = √3 / 3 := by
  rw [cot_eq_cos_div_sin, cos_pi_div_three, sin_pi_div_three,
    div_div_div_cancel_right₀ two_ne_zero, sqrt_div_self']

/-- `Real.cot` is strictly antitone on `(0, π)`. -/
theorem strictAntiOn_cot : StrictAntiOn cot (Ioo 0 π) := fun x hx y hy hxy ↦ by
  have h := strictMonoOn_tan ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith : π / 2 - y < π / 2 - x)
  rwa [tan_pi_div_two_sub, tan_pi_div_two_sub, tan_inv_eq_cot, tan_inv_eq_cot] at h

/-- For positive `u, v` with `u + v ≤ π / 2`, we have `2 ≤ cot u + cot v`. -/
theorem two_le_cot_add_cot {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v ≤ π / 2) :
    2 ≤ cot u + cot v := by
  have hsu : 0 < sin u := sin_pos_of_mem_Ioo ⟨hu, by linarith [pi_pos]⟩
  have hcu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  -- `cot v ≥ cot (π / 2 - u) = sin u / cos u` and `cot u + sin u / cos u = 2 / sin (2 * u) ≥ 2`.
  have hv' : sin u / cos u ≤ cot v := by
    rw [← cos_pi_div_two_sub u, ← sin_pi_div_two_sub u, ← cot_eq_cos_div_sin]
    exact strictAntiOn_cot.antitoneOn ⟨hv, by linarith [pi_pos]⟩
      ⟨by linarith, by linarith [pi_pos]⟩ (by linarith)
  have hsum : 2 ≤ cot u + sin u / cos u := by
    rw [cot_eq_cos_div_sin, div_add_div _ _ hsu.ne' hcu.ne', ← sq, ← sq, cos_sq_add_sin_sq,
      le_div_iff₀ (mul_pos hsu hcu)]
    nlinarith [sin_two_mul u, sin_le_one (2 * u)]
  linarith

/-- **The cotangent near its pole**: `|cot (π t)| ≤ (2 |t|)⁻¹` for `|t| ≤ 1/2`, by Jordan's
inequality `sin x ≥ 2x/π` on `[0, π/2]`. At `t = 0` both sides are `0`. -/
theorem abs_cot_pi_mul_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |cot (π * t)| ≤ (2 * |t|)⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [cot_eq_cos_div_sin]
  have hsin : 2 * |t| ≤ |sin (π * t)| := by
    have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos pi_pos]
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (by rw [habs]; nlinarith [pi_pos]), habs]
    have := mul_le_sin (x := π * |t|) (by positivity) (by nlinarith [pi_pos])
    rwa [← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at this
  rw [cot_eq_cos_div_sin, abs_div, div_le_iff₀ ((by positivity : (0 : ℝ) < 2 * |t|).trans_le hsin)]
  calc |cos (π * t)| ≤ 1 := abs_cos_le_one _
    _ = (2 * |t|)⁻¹ * (2 * |t|) := (inv_mul_cancel₀ (by positivity)).symm
    _ ≤ (2 * |t|)⁻¹ * |sin (π * t)| := by gcongr

end Real
