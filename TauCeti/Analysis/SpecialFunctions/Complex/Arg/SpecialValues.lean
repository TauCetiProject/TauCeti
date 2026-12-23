/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Special values of the argument of a complex number

Mathlib evaluates `Complex.arg` at `1`, `-1`, `I` and `-I`. This file adds two points on the
diagonals of the upper half-plane.

## Main results

* `Complex.arg_one_add_I`: `arg (1 + i) = π / 4`.
* `Complex.arg_neg_one_add_I`: `arg (-1 + i) = 3π / 4`.
-/

public section

namespace Complex

open scoped Real

/-- The argument of `1 + i` is `π / 4`. -/
@[simp]
theorem arg_one_add_I : arg (1 + I) = π / 4 := by
  rw [arg_eq_arctan_of_re_pos (by simp)]
  simp

/-- The argument of `-1 + i` is `3π / 4`. -/
@[simp]
theorem arg_neg_one_add_I : arg (-1 + I) = 3 * π / 4 := by
  have h : Real.arctan ((-1 + I).re / (-1 + I).im) = -(π / 4) := by simp [Real.arctan_neg]
  rw [arg_eq_pi_div_two_sub_arctan_of_im_pos (by simp), h]
  ring

end Complex
