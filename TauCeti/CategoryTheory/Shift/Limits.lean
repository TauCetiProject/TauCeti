/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Shift.ShiftSequence

/-!
# Limits of shifted functors

`CategoryTheory.Functor.preservesLimits_shift` transfers preservation of limits of a given
size along the natural isomorphism from precomposition by a shift to the shifted functor.
-/

public section

universe a b

namespace CategoryTheory.Functor

open Limits

/-- If a functor with a shift sequence indexed by an additive group preserves limits
of a given size, then each shift preserves limits of the same size. -/
theorem preservesLimits_shift {D A : Type*} [Category* D] [Category* A]
    {G : Type*} [AddGroup G] [HasShift D G] (F : D ⥤ A) [F.ShiftSequence G]
    [PreservesLimitsOfSize.{a, b} F] (q : G) :
    PreservesLimitsOfSize.{a, b} (F.shift q) :=
  preservesLimits_of_natIso (F.isoShift q)

end CategoryTheory.Functor
