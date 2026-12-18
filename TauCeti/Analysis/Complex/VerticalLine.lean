/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Vertical lines off the imaginary axis

The vertical line `t ↦ w + it` (`t : ℝ`) through a point `w` with `Re w ≠ 0` misses `0`
(`Complex.add_I_mul_ne_zero`, `Complex.sub_I_mul_ne_zero`). Two such lines traversed in opposite
directions stay at comparable distance from `0`: since `(w + it) + (z − it) = w + z`, for
`Re z > 0` one has `‖w + it‖ ≤ (1 + ‖w + z‖ / Re z) ‖z − it‖` for every real `t`
(`Complex.norm_add_I_mul_le_mul_norm_sub_I_mul`). These comparisons control integrands along
vertical lines such as Cauchy's Beta integrand `(w + it)^{−a} (z − it)^{−b}`.

## Main results

* `Complex.add_I_mul_ne_zero`, `Complex.sub_I_mul_ne_zero`: `w ± it ≠ 0` when `Re w ≠ 0`.
* `Complex.norm_add_I_mul_le_mul_norm_sub_I_mul`: `‖w + it‖ ≤ (1 + ‖w + z‖ / Re z) ‖z − it‖`
  for `Re z > 0`.
-/

public section

namespace Complex

variable {w z : ℂ}

/-- A point `w + it` of the vertical line through `w` is nonzero when `Re w ≠ 0`. -/
theorem add_I_mul_ne_zero (hw : w.re ≠ 0) (t : ℝ) : w + I * t ≠ 0 := fun h => by
  simpa [hw] using congrArg re h

/-- A point `w − it` of the vertical line through `w` is nonzero when `Re w ≠ 0`. -/
theorem sub_I_mul_ne_zero (hw : w.re ≠ 0) (t : ℝ) : w - I * t ≠ 0 := fun h => by
  simpa [hw] using congrArg re h

/-- For `Re z > 0` and real `t`, `‖w + it‖ ≤ (1 + ‖w + z‖ / Re z) ‖z − it‖`: the two points add up
to `w + z`, and `‖z − it‖ ≥ Re z`. -/
theorem norm_add_I_mul_le_mul_norm_sub_I_mul (w : ℂ) (hz : 0 < z.re) (t : ℝ) :
    ‖w + I * t‖ ≤ (1 + ‖w + z‖ / z.re) * ‖z - I * t‖ := by
  have hsum : w + z - (z - I * t) = w + I * t := by ring
  have h₁ : ‖w + I * t‖ ≤ ‖w + z‖ + ‖z - I * t‖ := hsum ▸ norm_sub_le (w + z) (z - I * t)
  have h₂ : z.re ≤ ‖z - I * t‖ := by simpa using re_le_norm (z - I * t)
  have h₃ : ‖w + z‖ ≤ ‖w + z‖ / z.re * ‖z - I * t‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    gcongr
  linarith

end Complex
