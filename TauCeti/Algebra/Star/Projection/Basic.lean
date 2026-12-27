/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.GroupWithZero.Idempotent
import TauCeti.Algebra.Star.Basic

/-!
# Star projections with nonzero left cancellation

With nonzero left cancellation and an antimultiplicative involution, the only star projections
are zero and one.
-/

public section

/-- With nonzero left cancellation and an antimultiplicative involution, the only star
projections are zero and one. -/
theorem TauCeti.isStarProjection_iff_eq_zero_or_one {A : Type*}
    [MonoidWithZero A] [StarMul A] [IsLeftCancelMulZero A] (p : A) :
    IsStarProjection p ↔ p = 0 ∨ p = 1 := by
  rw [isStarProjection_iff, IsIdempotentElem.iff_eq_zero_or_one]
  refine and_iff_left_of_imp ?_
  rintro (rfl | rfl)
  · exact isSelfAdjoint_iff.mpr TauCeti.star_zero_of_starMul
  · exact (IsStarProjection.one A).isSelfAdjoint
