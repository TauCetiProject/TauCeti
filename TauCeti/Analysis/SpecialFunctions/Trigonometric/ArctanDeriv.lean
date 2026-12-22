/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp

/-!
# The second and third derivatives of `arctan`

Mathlib's `Real.deriv_arctan` gives the first derivative `1 / (1 + x²)` of `Real.arctan`. This file
differentiates it twice more.

## Main results

* `Real.iteratedDeriv_two_arctan`: the second derivative of `arctan` is `-2x / (1 + x²)²`.
* `Real.iteratedDeriv_three_arctan`: the third derivative of `arctan` is
  `(6x² - 2) / (1 + x²)³`.
-/

public section

namespace Real

/-- The second derivative of `arctan` is `x ↦ -2x / (1 + x²)²`. -/
theorem iteratedDeriv_two_arctan :
    iteratedDeriv 2 arctan = fun x => -(2 * x) / (1 + x ^ 2) ^ 2 := by
  ext x
  have hx : 1 + x ^ 2 ≠ 0 := by positivity
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_arctan]
  refine ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_pow 2 x).const_add 1)
    hx).deriv.trans ?_
  field_simp
  ring

/-- The third derivative of `arctan` is `x ↦ (6x² - 2) / (1 + x²)³`. -/
theorem iteratedDeriv_three_arctan :
    iteratedDeriv 3 arctan = fun x => (6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3 := by
  ext x
  have hx : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  rw [iteratedDeriv_succ, iteratedDeriv_two_arctan]
  refine ((((hasDerivAt_id' x).const_mul 2).fun_neg).fun_div
    (((hasDerivAt_pow 2 x).const_add 1).fun_pow 2) hx).deriv.trans ?_
  field_simp
  ring

end Real
