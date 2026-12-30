/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The real fourth root

The square of the fourth root `x ^ (1 / 4)` of a nonnegative real number `x` is `√x`. Its fourth
power is `x`, by Mathlib's `Real.rpow_inv_natCast_pow`.

## Main results

* `Real.rpow_one_div_four_sq`: `(x ^ (1 / 4)) ^ 2 = √x` for `0 ≤ x`.
-/

public section

namespace Real

/-- `(x ^ (1 / 4)) ^ 2 = √x` for `0 ≤ x`. -/
theorem rpow_one_div_four_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 2 = √x := by
  rw [show (1 / 4 : ℝ) = 1 / 2 / 2 by norm_num, rpow_div_two_sq hx, sqrt_eq_rpow]

end Real
