/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Roots of the reciprocal quadratic `X² - y X + 1` on the unit circle

For real `y`, the roots of `X² - y X + 1` are `z` and `z⁻¹`. When `|y| ≤ 2` the discriminant
`y² - 4` is not positive, so either the roots are complex conjugate, and then `z conj z = 1`, or
`y = ± 2` and the root is `± 1`. In both cases the roots lie on the unit circle. This is the fact
behind the conjugates of Salem numbers on the unit circle and the eigenvalues of `2 × 2` matrices
of determinant one and trace at most `2` in absolute value.

## Main results

* `TauCeti.norm_eq_one_of_sq_sub_mul_add_one_eq_zero`: the roots of `X² - y X + 1` lie on the unit
  circle when `y` is real with `|y| ≤ 2`.
-/

public section

namespace TauCeti

/-- The complex roots of `X² - y X + 1`, for real `y` with `|y| ≤ 2`, lie on the unit circle. -/
theorem norm_eq_one_of_sq_sub_mul_add_one_eq_zero {y : ℝ} (hy : |y| ≤ 2) {z : ℂ}
    (hz : z ^ 2 - y * z + 1 = 0) : ‖z‖ = 1 := by
  -- `2 z.re = y`, as `(2 z.re - y) ^ 2 = y ^ 2 - 4 ≤ 0` for a real root, and then
  -- `z.im ^ 2 = 1 - z.re ^ 2`.
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.zero_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  have ha : 2 * z.re = y := by
    have h : z.im * (2 * z.re - y) = 0 := by linarith
    rcases mul_eq_zero.mp h with hb | h
    · rw [hb] at hre
      have h0 : (2 * z.re - y) ^ 2 = 0 := le_antisymm
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hy₂) (neg_le_iff_add_nonneg.mp hy₁)])
        (sq_nonneg _)
      linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h0]
    · linarith
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, Complex.sq_norm, Complex.normSq_apply]
  nlinarith

end TauCeti
