/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Rigid.ClosedUnderDuals
import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Functor

/-!
# Full monoidal subcategories of ribbon categories

Let `P` be a property of the objects of a ribbon category that holds for the unit and is closed
under tensor products and under right and left duals. Then the full subcategory on `P` is ribbon.

## Main results

* `CategoryTheory.ObjectProperty.ribbonFullSubcategory`: the full subcategory is ribbon.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [BalancedCategory C]
  [RigidCategory C]

/-- **A full monoidal subcategory of a ribbon category closed under duals is ribbon.** -/
instance ribbonFullSubcategory [RibbonCategory C] (P : ObjectProperty C) [P.IsMonoidal]
    [P.IsClosedUnderRightDuals] [P.IsClosedUnderLeftDuals] : RibbonCategory P.FullSubcategory :=
  P.ι.ribbonCategory_of_faithful

end CategoryTheory.ObjectProperty
