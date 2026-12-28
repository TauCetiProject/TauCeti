/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Sqrt

/-!
# The principal square root and the sector `|ph z| ≤ π/4`

The closed sector `|ph z| ≤ π/4` (with `0`) is `{z | |Im z| ≤ Re z}`, and the open sector
`|ph z| < π/4` is `{z | |Im z| < Re z}`. Squaring maps them to the closed and the open right
half-plane, since `Re z² = (Re z)² − (Im z)²`, and the principal square root maps back. This is the
range on which a Gaussian `e^{−z²t²}` stays bounded, respectively decays, as `t → ∞`.

## Main results

* `Complex.sq_re_nonneg_iff`, `Complex.sq_re_pos_iff`: for `Re z ≥ 0`, the sign of `Re z²`.
* `Complex.abs_im_sqrt_le_re_iff`, `Complex.abs_im_sqrt_lt_re_iff`: `√w` lies in the closed
  (open) sector exactly when `w` lies in the closed (open) right half-plane.
* `Complex.sqrt_div_of_re_nonneg_of_re_pos`: `√(z/w) = √z/√w` for `Re z ≥ 0` and `Re w > 0`.
-/

public section

namespace Complex

variable {z w : ℂ}

/-- In the closed right half-plane, `Re z² ≥ 0` exactly on the sector `|Im z| ≤ Re z`. -/
theorem sq_re_nonneg_iff (hz : 0 ≤ z.re) : 0 ≤ (z ^ 2).re ↔ |z.im| ≤ z.re := by
  rw [show (z ^ 2).re = z.re ^ 2 - z.im ^ 2 by simp [sq], sub_nonneg, sq_le_sq, abs_of_nonneg hz]

/-- In the closed right half-plane, `Re z² > 0` exactly on the sector `|Im z| < Re z`. -/
theorem sq_re_pos_iff (hz : 0 ≤ z.re) : 0 < (z ^ 2).re ↔ |z.im| < z.re := by
  rw [show (z ^ 2).re = z.re ^ 2 - z.im ^ 2 by simp [sq], sub_pos, sq_lt_sq, abs_of_nonneg hz]

/-- A nonzero point of the sector `|Im z| ≤ Re z` has positive real part. -/
theorem re_pos_of_abs_im_le_re (hz : |z.im| ≤ z.re) (h0 : z ≠ 0) : 0 < z.re := by
  refine ((abs_nonneg _).trans hz).lt_of_ne' fun h ↦ h0 (Complex.ext h ?_)
  rwa [h, abs_nonpos_iff] at hz

/-- The principal square root of `w` lies in the closed sector `|ph z| ≤ π/4` exactly when
`Re w ≥ 0`. -/
theorem abs_im_sqrt_le_re_iff : |(sqrt w).im| ≤ (sqrt w).re ↔ 0 ≤ w.re := by
  rw [← sq_re_nonneg_iff (sqrt_re_nonneg w), sq_sqrt]

/-- The principal square root of `w` lies in the open sector `|ph z| < π/4` exactly when
`Re w > 0`. -/
theorem abs_im_sqrt_lt_re_iff : |(sqrt w).im| < (sqrt w).re ↔ 0 < w.re := by
  rw [← sq_re_pos_iff (sqrt_re_nonneg w), sq_sqrt]

/-- The principal square root splits across a quotient `z / w` with `Re z ≥ 0` and `Re w > 0`. -/
theorem sqrt_div_of_re_nonneg_of_re_pos (hz : 0 ≤ z.re) (hw : 0 < w.re) :
    sqrt (z / w) = sqrt z / sqrt w := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hx := abs_im_sqrt_le_re_iff.2 hz
  have hx0 := re_pos_of_abs_im_le_re hx (sqrt_eq_zero_iff.not.2 hz0)
  have hy := abs_im_sqrt_lt_re_iff.2 hw
  have hy0 := (abs_nonneg _).trans_lt hy
  rw [← sqrt_sq_of_re_pos (z := sqrt z / sqrt w), div_pow, sq_sqrt, sq_sqrt]
  rw [div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 fun h ↦ by simp [h] at hy0)
  have h : -((sqrt z).im * (sqrt w).im) < (sqrt z).re * (sqrt w).re :=
    calc _ ≤ |(sqrt z).im| * |(sqrt w).im| := by
          rw [← abs_mul]
          exact neg_le_abs _
      _ < _ := mul_lt_mul' hx hy (abs_nonneg _) hx0
  linarith

end Complex
