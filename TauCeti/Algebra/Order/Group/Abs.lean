/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs

/-! # Absolute values of monotone additive maps -/

public section

/-- The absolute value of a monotone additive map is bounded by its value at the absolute value. -/
theorem TauCeti.abs_apply_le_apply_abs {E A F : Type*}
    [AddCommGroup E] [Lattice E] [AddCommGroup A] [Lattice A]
    [FunLike F E A] [AddMonoidHomClass F E A] (f : F) (hf : Monotone f) (x : E) :
    |f x| ≤ f |x| :=
  sup_le (hf (le_abs_self x)) (by simpa only [map_neg] using hf (neg_le_abs x))
