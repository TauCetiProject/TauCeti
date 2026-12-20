/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Vertical lines off the imaginary axis

Two vertical lines `t ↦ w + it` and `t ↦ z − it` (`t : ℝ`), traversed in opposite directions,
stay at comparable distance from `0`: since `(w + it) + (z − it) = w + z`, for
`Re z ≠ 0` one has `‖w + it‖ ≤ (1 + ‖w + z‖ / |Re z|) ‖z − it‖` for every real `t`
(`Complex.norm_add_I_mul_le_mul_norm_sub_I_mul`). These comparisons control integrands along
vertical lines such as Cauchy's Beta integrand `(w + it)^{−a} (z − it)^{−b}`.

## Main results

* `Complex.norm_add_I_mul_le_mul_norm_sub_I_mul`: `‖w + it‖ ≤ (1 + ‖w + z‖ / |Re z|) ‖z − it‖`
  for `Re z ≠ 0`.
-/

public section

namespace Complex

/-- Every point on the vertical line through `z` has norm at least `|Re z|`. -/
theorem abs_re_le_norm_sub_I_mul (z : ℂ) (t : ℝ) : |z.re| ≤ ‖z - I * t‖ := by
  simpa using abs_re_le_norm (z - I * t)

/-- The norm stays positive along a vertical line off the imaginary axis. -/
theorem norm_sub_I_mul_pos (z : ℂ) (hz : z.re ≠ 0) (t : ℝ) : 0 < ‖z - I * t‖ :=
  (abs_pos.mpr hz).trans_le (abs_re_le_norm_sub_I_mul z t)

variable {z : ℂ}

/-- For `Re z ≠ 0` and real `t`, `‖w + it‖ ≤ (1 + ‖w + z‖ / |Re z|) ‖z − it‖`: the two points add up
to `w + z`, and `‖z − it‖ ≥ |Re z|`. -/
theorem norm_add_I_mul_le_mul_norm_sub_I_mul (w : ℂ) (hz : z.re ≠ 0) (t : ℝ) :
    ‖w + I * t‖ ≤ (1 + ‖w + z‖ / |z.re|) * ‖z - I * t‖ := by
  have hsum : w + z - (z - I * t) = w + I * t := by ring
  have h₁ : ‖w + I * t‖ ≤ ‖w + z‖ + ‖z - I * t‖ := hsum ▸ norm_sub_le (w + z) (z - I * t)
  have h₂ := abs_re_le_norm_sub_I_mul z t
  have h₃ : ‖w + z‖ ≤ ‖w + z‖ / |z.re| * ‖z - I * t‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hz)]
    gcongr
  linarith

end Complex
