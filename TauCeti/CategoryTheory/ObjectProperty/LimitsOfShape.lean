/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape

/-!
# Limit closure of object properties

The intersection of two properties of objects closed under limits of shape `J` is closed under
limits of shape `J`. Mathlib has this for intersections `⨅ i, P i` of a family of properties; the
instance here applies to the form `P ⊓ Q`. In particular it covers closure under binary products,
`CategoryTheory.ObjectProperty.IsClosedUnderBinaryProducts`.

For the dual notion see `TauCeti.CategoryTheory.ObjectProperty.ColimitsOfShape`.
-/

public section

namespace CategoryTheory.ObjectProperty

/-- The intersection of two properties closed under limits of shape `J` is closed under limits of
shape `J`. -/
instance {C : Type*} [Category* C] {P Q : ObjectProperty C} {J : Type*} [Category* J]
    [P.IsClosedUnderLimitsOfShape J] [Q.IsClosedUnderLimitsOfShape J] :
    (P ⊓ Q).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := le_inf
    ((limitsOfShape_monotone J inf_le_left).trans (limitsOfShape_le P J))
    ((limitsOfShape_monotone J inf_le_right).trans (limitsOfShape_le Q J))

end CategoryTheory.ObjectProperty
