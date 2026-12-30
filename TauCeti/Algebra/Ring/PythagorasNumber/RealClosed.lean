/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Ring.PythagorasNumber.Basic
import Mathlib.Algebra.Ring.Semireal.Basic

/-!
# The Pythagoras number of a real closed field

Every sum of squares in a real closed field is a square, so the Pythagoras number is `1`
(`TauCeti.pythagorasNumber_of_isRealClosed`).
-/

public section

namespace TauCeti

/-- The Pythagoras number of a real closed field is `1`. -/
@[simp]
theorem pythagorasNumber_of_isRealClosed (R : Type*) [Field R] [IsRealClosed R] :
    pythagorasNumber R = 1 := by
  refine pythagorasNumber_eq_one_iff.2 fun x hx ↦ ?_
  refine (IsRealClosed.isSquare_or_isSquare_neg x).elim id fun h ↦ ?_
  rw [IsFormallyReal.eq_zero_of_isSumSq_of_isSumSq_neg hx h.isSumSq]
  exact .zero

end TauCeti
