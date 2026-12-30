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

`CategoryTheory.Functor.preservesLimits_shift` transfers preservation of small limits
along the natural isomorphism from precomposition by a shift to the given shifted functor.
-/

public section

namespace CategoryTheory.Functor

open Limits

/-- Each integer shift of a functor with a shift sequence preserves small limits
if the functor preserves small limits. -/
theorem preservesLimits_shift {D A : Type*} [Category* D] [Category* A] [HasShift D ℤ]
    (F : D ⥤ A) [F.ShiftSequence ℤ] [PreservesLimits F] (q : ℤ) :
    PreservesLimits (F.shift q) :=
  preservesLimits_of_natIso (F.isoShift q)

end CategoryTheory.Functor
