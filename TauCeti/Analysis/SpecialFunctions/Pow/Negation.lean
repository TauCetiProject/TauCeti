/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Principal powers of `-z` off the real axis

For `z` off the real axis the principal arguments of `z` and `-z` differ by `π`, with a sign that
depends on the half-plane. The principal powers therefore differ by a factor `e^{∓sπi}`, which is
written here with the sign of `Im z`.

## Main results

* `Complex.neg_cpow_of_im_ne_zero`: `(-z)^s = e^{-σsπi} z^s` with `σ` the sign of `Im z ≠ 0`.
* `Complex.exp_sign_mul_mul_I`: `e^{σxi} = cos x + σ i sin x` with `σ` the sign of a real `r ≠ 0`.
-/

public section

open scoped Real

namespace Complex

/-- For `z` off the real axis, `(-z)^s = e^{-σsπi} z^s`, where `σ` is the sign of `Im z`: the factor
is `e^{-sπi}` in the upper and `e^{sπi}` in the lower half-plane. -/
theorem neg_cpow_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (s : ℂ) :
    (-z) ^ s = exp (-(Real.sign z.im * (s * π * I))) * z ^ s := by
  rcases hz.lt_or_gt with h | h
  · rw [TauCeti.neg_cpow_of_arg_nonpos (arg_neg_iff.mpr h).le, Real.sign_of_neg h, ofReal_neg,
      ofReal_one, neg_one_mul, neg_neg]
  · rw [TauCeti.neg_cpow_of_arg_pos (arg_pos_of_im_pos h), Real.sign_of_pos h, ofReal_one, one_mul]

/-- `e^{σxi} = cos x + σ i sin x` for complex `x`, where `σ = ±1` is the sign of a nonzero real
number. -/
theorem exp_sign_mul_mul_I {r : ℝ} (hr : r ≠ 0) (x : ℂ) :
    exp (Real.sign r * (x * I)) = cos x + Real.sign r * sin x * I := by
  rcases hr.lt_or_gt with h | h
  · rw [Real.sign_of_neg h, ofReal_neg, ofReal_one, neg_one_mul, ← neg_mul, exp_mul_I, cos_neg,
      sin_neg, neg_one_mul]
  · rw [Real.sign_of_pos h, ofReal_one, one_mul, one_mul, exp_mul_I]

end Complex
