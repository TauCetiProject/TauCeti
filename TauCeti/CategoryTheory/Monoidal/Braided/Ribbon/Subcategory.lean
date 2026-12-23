/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Functor

/-!
# Full monoidal subcategories of ribbon categories

Let `P` be a property of the objects of a ribbon category that holds for the unit and is closed
under tensor products. If the full subcategory on `P` is rigid, then it is ribbon. The duals of the
subcategory need not be the ambient ones. If `P` is closed under right and left duals, the
subcategory is rigid by `CategoryTheory.ObjectProperty.fullRigidSubcategory`.

## Main results

* `CategoryTheory.ObjectProperty.fullRibbonSubcategory`: the full subcategory is ribbon.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [BalancedCategory C]
  [RigidCategory C]

/-- **A rigid full monoidal subcategory of a ribbon category is ribbon**, for any choice of duals in
the subcategory. -/
instance fullRibbonSubcategory [RibbonCategory C] (P : ObjectProperty C) [P.IsMonoidal]
    [RigidCategory P.FullSubcategory] : RibbonCategory P.FullSubcategory :=
  P.ι.ribbonCategory_of_faithful

end CategoryTheory.ObjectProperty
