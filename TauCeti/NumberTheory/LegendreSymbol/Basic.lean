/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Basic relations for the Legendre symbol

`legendreSym.quadraticChar_apply_intCast` identifies the quadratic character of `ZMod p`
on integer casts with `legendreSym`, as defined in `Mathlib.NumberTheory.LegendreSymbol.Basic`.
-/

public section

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `ZMod p` on an integer cast is the Legendre symbol. -/
theorem legendreSym.quadraticChar_apply_intCast (a : ℤ) :
    quadraticChar (ZMod p) (a : ZMod p) = legendreSym p a := rfl
