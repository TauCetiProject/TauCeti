/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Powers of `max 1 ‖x‖` are submultiplicative

On a seminormed group, `f x = max 1 ‖x‖ ^ q` with `q ≥ 0` is submultiplicative up to a constant:
`f (x * y) ≤ 2 ^ q * f x * f y` (`TauCeti.max_one_norm_mul_rpow_le`), and in additive notation
`f (x + y) ≤ 2 ^ q * f x * f y` (`TauCeti.max_one_norm_add_rpow_le`). So results on
submultiplicative functions apply to moments of order `q`. The power `‖x‖ ^ q` itself is not
submultiplicative in this sense for `q > 0`: on `ℝ`, take `x = 0` and `y = 1`.
-/

public section

namespace TauCeti

/-- For `q ≥ 0`, `x ↦ max 1 ‖x‖ ^ q` is submultiplicative on a seminormed group, up to the constant
`2 ^ q`. -/
@[to_additive max_one_norm_add_rpow_le
  /-- For `q ≥ 0`, `x ↦ max 1 ‖x‖ ^ q` satisfies `f (x + y) ≤ 2 ^ q * f x * f y` on a seminormed
  additive group. -/]
theorem max_one_norm_mul_rpow_le {E : Type*} [SeminormedGroup E] {q : ℝ} (hq : 0 ≤ q) (x y : E) :
    max 1 ‖x * y‖ ^ q ≤ 2 ^ q * max 1 ‖x‖ ^ q * max 1 ‖y‖ ^ q := by
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hq
  have hx1 := le_max_left 1 ‖x‖
  have hy1 := le_max_left 1 ‖y‖
  have hx := le_max_right 1 ‖x‖
  have hy := le_max_right 1 ‖y‖
  exact max_le (by nlinarith) ((norm_mul_le' x y).trans (by nlinarith))

end TauCeti
