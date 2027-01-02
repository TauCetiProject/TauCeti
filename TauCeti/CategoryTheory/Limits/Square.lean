/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Square

/-!
# Limits and colimits in the category of commutative squares

The category `Square C` of commutative squares in `C` has all limits and colimits of a given shape
that `C` has, since it is equivalent to the category of arrows of the category of arrows of `C`.
-/

public section

namespace CategoryTheory.Square

open Limits

variable {C : Type*} [Category* C] {J : Type*} [Category* J]

/-- Commutative squares in `C` have the limits of shape `J` that `C` has. -/
instance hasLimitsOfShape [HasLimitsOfShape J C] : HasLimitsOfShape J (Square C) :=
  Adjunction.hasLimitsOfShape_of_equivalence arrowArrowEquivalence.functor

/-- Commutative squares in `C` have the colimits of shape `J` that `C` has. -/
instance hasColimitsOfShape [HasColimitsOfShape J C] : HasColimitsOfShape J (Square C) :=
  Adjunction.hasColimitsOfShape_of_equivalence arrowArrowEquivalence.functor

end CategoryTheory.Square
