/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Real points avoid non-real complex numbers

A complex number with nonzero imaginary part differs from every real number, and hence avoids the
image in `ℂ` of any subset of `ℝ`. In the forms `(t : ℂ) - z ≠ 0` and `z ∉ ((↑) : ℝ → ℂ) '' s`
these give the nonvanishing of kernels such as `(t - z)⁻¹` and the off-support condition for Cauchy
and resolvent (Stieltjes) transforms on the real line.

The squared distance from a real point `x` to `z` is `(x - Re z) ^ 2 + (Im z) ^ 2`
(`Complex.normSq_ofReal_sub`), the denominator of the Poisson kernel of the upper half-plane. It is
also the denominator of the real and imaginary parts of `(x - z)⁻¹` (`Complex.re_inv_ofReal_sub`,
`Complex.im_inv_ofReal_sub`).
-/

public section

namespace Complex

/-- For non-real `z`, the point `t - z` is nonzero for every real `t`. -/
theorem ofReal_sub_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) - z ≠ 0 :=
  fun h ↦ hz (by simpa using congrArg im h)

/-- A complex number with nonzero imaginary part does not belong to the image of any real set in
`ℂ`. -/
theorem notMem_image_ofReal_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) {s : Set ℝ} :
    z ∉ ((↑) : ℝ → ℂ) '' s := by
  rintro ⟨t, -, rfl⟩
  exact hz (ofReal_im t)

/-- The squared distance from a real point `x` to `z` is `(x - Re z) ^ 2 + (Im z) ^ 2`. -/
theorem normSq_ofReal_sub (z : ℂ) (x : ℝ) :
    normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
  simp only [normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]
  ring

/-- For a real point `x`, the real part of `(x - z)⁻¹` is
`(x - Re z) / ((x - Re z) ^ 2 + (Im z) ^ 2)`. -/
theorem re_inv_ofReal_sub (z : ℂ) (x : ℝ) :
    (((x : ℂ) - z)⁻¹).re = (x - z.re) / ((x - z.re) ^ 2 + z.im ^ 2) := by
  rw [inv_re, normSq_ofReal_sub, sub_re, ofReal_re]

/-- For a real point `x`, the imaginary part of `(x - z)⁻¹` is
`Im z / ((x - Re z) ^ 2 + (Im z) ^ 2)`. -/
theorem im_inv_ofReal_sub (z : ℂ) (x : ℝ) :
    (((x : ℂ) - z)⁻¹).im = z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
  rw [inv_im, normSq_ofReal_sub, sub_im, ofReal_im, zero_sub, neg_neg]

end Complex
