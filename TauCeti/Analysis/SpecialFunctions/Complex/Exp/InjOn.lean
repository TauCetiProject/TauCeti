/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Injectivity of the complex exponential on horizontal strips

The complex exponential has period `2π i`, so it is injective on every horizontal strip
`{x | x.im ∈ [a, b)}` of height `b - a ≤ 2π`. Mathlib's `Complex.exp_inj_of_neg_pi_lt_of_le_pi`
is the case of the strip `-π < im ≤ π`, and `Circle.exp_injOn_Ico` is the real version for
`t ↦ exp (t i)`. The strip version follows from `Complex.eq_of_exp_eq_of_abs_im_sub_lt`.

## Main results

* `TauCeti.Complex.exp_injOn_im_mem_Ico`: `exp` is injective on `{x | x.im ∈ Set.Ico a b}` when
  `b - a ≤ 2π`.

The statement for the strip `-π ≤ im < π` is adapted from the Lean project `lean-NASC`
(https://github.com/bjbraams/lean-NASC), file `NASC/Support/Analysis.lean`
(`exp_injOn_im_mem_Ico`).
-/

public section

open Real

namespace TauCeti

namespace Complex

/-- The complex exponential is injective on the horizontal strip `{x | x.im ∈ [a, b)}` of height
`b - a ≤ 2π`. -/
theorem exp_injOn_im_mem_Ico {a b : ℝ} (h : b - a ≤ 2 * π) :
    Set.InjOn _root_.Complex.exp {x : ℂ | x.im ∈ Set.Ico a b} := fun x hx y hy hxy ↦
  -- The imaginary parts differ by less than `b - a ≤ 2π`.
  _root_.Complex.eq_of_exp_eq_of_abs_im_sub_lt hxy (by
    rw [_root_.Complex.sub_im, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

end Complex

end TauCeti
