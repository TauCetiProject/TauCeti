/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-!
# Decimal values of the real exponential at negative rationals

This file gives `e^(-3/2)` and `e^(-8/9)` to six decimal places, in the style of Mathlib's
`Real.exp_neg_one_gt_d9`. Both enclosures come from Mathlib's `dyadic_interval` tactic.

## Main results

* `Real.abs_exp_neg_three_div_two_sub_lt`: `|e^(-3/2) - 0.223130| < 0.000001`.
* `Real.abs_exp_neg_eight_div_nine_sub_lt`: `|e^(-8/9) - 0.411112| < 0.000001`.
-/

public section

namespace Real

/-- `e^(-3/2)` to six decimal places. -/
theorem abs_exp_neg_three_div_two_sub_lt : |exp (-(3 / 2)) - 0.223130| < 0.000001 := by
  rw [abs_lt]
  constructor <;> dyadic_interval +kernel [prec := 30]

/-- `e^(-8/9)` to six decimal places. -/
theorem abs_exp_neg_eight_div_nine_sub_lt : |exp (-(8 / 9)) - 0.411112| < 0.000001 := by
  rw [abs_lt]
  constructor <;> dyadic_interval +kernel [prec := 30]

end Real
