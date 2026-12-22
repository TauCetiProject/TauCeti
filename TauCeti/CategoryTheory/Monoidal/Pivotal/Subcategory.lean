/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual
public import TauCeti.CategoryTheory.Monoidal.Rigid.ClosedUnderDuals

/-!
# Closure under duals in a pivotal category

In a pivotal category, right and left duals are isomorphic, so a property of objects closed under
isomorphisms and right duals is closed under left duals, and conversely. The full subcategory on
such a property is therefore rigid as soon as the property also holds for the unit and is closed
under tensor products.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderLeftDuals_of_pivotal`: closure under isomorphisms and
  right duals implies closure under left duals.
* `CategoryTheory.ObjectProperty.isClosedUnderRightDuals_of_pivotal`: closure under isomorphisms and
  left duals implies closure under right duals.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C)

/-- In a pivotal category, a property closed under isomorphisms and right duals is closed under left
duals, since `ᘁX ≅ Xᘁ`. -/
theorem isClosedUnderLeftDuals_of_pivotal [RigidCategory C] [PivotalCategory C]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderRightDuals] : P.IsClosedUnderLeftDuals where
  prop_leftDual hX := P.prop_of_iso (leftDualIsoRightDual _).symm (prop_rightDual hX)

/-- In a pivotal category, a property closed under isomorphisms and left duals is closed under right
duals, since `ᘁX ≅ Xᘁ`. -/
theorem isClosedUnderRightDuals_of_pivotal [RigidCategory C] [PivotalCategory C]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderLeftDuals] : P.IsClosedUnderRightDuals where
  prop_rightDual hX := P.prop_of_iso (leftDualIsoRightDual _) (prop_leftDual hX)

end CategoryTheory.ObjectProperty
