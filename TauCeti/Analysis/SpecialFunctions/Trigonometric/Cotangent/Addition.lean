/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The cotangent difference formula

A difference of cotangents has a common denominator given by the product of the two sines.
-/

public section

namespace Complex

/-- The difference of two complex cotangents away from their poles. -/
theorem cot_sub_cot {x y : ℂ} (hx : sin x ≠ 0) (hy : sin y ≠ 0) :
    cot x - cot y = sin (y - x) / (sin x * sin y) := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_sub_div _ _ hx hy, sin_sub]
  ring

end Complex

namespace Real

/-- The difference of two real cotangents away from their poles. -/
theorem cot_sub_cot {x y : ℝ} (hx : sin x ≠ 0) (hy : sin y ≠ 0) :
    cot x - cot y = sin (y - x) / (sin x * sin y) := by
  apply Complex.ofReal_injective
  push_cast
  exact Complex.cot_sub_cot
    (by simpa only [← Complex.ofReal_sin, Complex.ofReal_ne_zero] using hx)
    (by simpa only [← Complex.ofReal_sin, Complex.ofReal_ne_zero] using hy)

end Real
