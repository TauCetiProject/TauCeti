/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The polar form of a complex exponential

Splitting `w = Re w + i Im w` writes `exp w` in polar form with modulus `‖exp w‖ = e^{Re w}`
and argument `Im w`: `exp w = ‖exp w‖ e^{i Im w}`. Unlike Mathlib's
`Complex.norm_mul_exp_arg_mul_I`, the angle here is `Im w`, which need not lie in `(-π, π]`;
this is the form in which a continuous logarithm `L` of a function gives a continuous argument
`Im L`. In particular `exp w` lies in the open right half-plane when `|Im w| < π / 2`.

## Main results

* `Complex.norm_exp_mul_exp_im_mul_I`: `‖exp w‖ * exp (Im w * I) = exp w`.
* `Complex.exp_re_pos`: `0 < Re (exp w)` for `|Im w| < π / 2`.
-/

public section

namespace Complex

/-- **Polar form of `exp w` with angle `Im w`.** `‖exp w‖ e^{i Im w} = exp w`. -/
theorem norm_exp_mul_exp_im_mul_I (w : ℂ) : ‖exp w‖ * exp (w.im * I) = exp w := by
  rw [norm_exp, ofReal_exp, ← exp_add, re_add_im]

/-- For `|Im w| < π / 2`, `exp w` lies in the open right half-plane. -/
theorem exp_re_pos {w : ℂ} (hw : |w.im| < Real.pi / 2) : 0 < (exp w).re := by
  rw [exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hw))

end Complex
