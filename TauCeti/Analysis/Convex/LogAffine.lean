/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Concavity of logarithms of affine functions

The affine arguments below are positive on their indicated domains.
-/

public section

open Set

namespace TauCeti

/-- The logarithm of an affine function with constant term one is concave wherever
the argument is positive. The slope may be zero. -/
theorem concaveOn_log_one_add_mul (o : ℝ) :
    ConcaveOn ℝ {x : ℝ | 0 < 1 + o * x} (fun x ↦ Real.log (1 + o * x)) := by
  have h := strictConcaveOn_log_one_add.concaveOn.comp_linearMap (LinearMap.mul ℝ ℝ o)
  convert h using 1
  · ext x
    change 0 < 1 + o * x ↔ -1 < o * x
    constructor <;> intro hx <;> linarith
  · rfl

/-- The logarithm of one minus the argument is strictly concave below one. -/
theorem strictConcaveOn_log_one_sub :
    StrictConcaveOn ℝ (Iio 1) (fun x ↦ Real.log (1 - x)) := by
  refine ((strictConcaveOn_log_Iio.translate_right (-1)).subset ?_ (convex_Iio 1)).congr ?_
  · intro x hx
    change -1 + x < 0
    linarith [mem_Iio.mp hx]
  · intro x _
    change Real.log (-1 + x) = _
    rw [show -1 + x = -(1 - x) by ring, Real.log_neg_eq_log]

end TauCeti
