/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# The projections of a reindexed biproduct

Mathlib's `CategoryTheory.Limits.biproduct.whiskerEquiv` is the isomorphism `⨁ f ≅ ⨁ g` given by a
bijection `e` of the index types and isomorphisms `g (e j) ≅ f j`. This file computes its composite
with the projections of `⨁ g`.

## Main results

* `CategoryTheory.Limits.biproduct.whiskerEquiv_hom_comp_π`
-/

public section

namespace CategoryTheory.Limits.biproduct

variable {C J K : Type*} [Category* C] [HasZeroMorphisms C]

/-- The projection of a reindexed biproduct to the term with index `e j` is the projection to the
term with index `j`, followed by the inverse of the comparison of the terms. -/
@[reassoc]
theorem whiskerEquiv_hom_comp_π {f : J → C} {g : K → C} (e : J ≃ K) (w : ∀ j, g (e j) ≅ f j)
    [HasBiproduct f] [HasBiproduct g] (j : J) :
    (biproduct.whiskerEquiv e w).hom ≫ biproduct.π g (e j) = biproduct.π f j ≫ (w j).inv := by
  rw [← Iso.eq_inv_comp, biproduct.whiskerEquiv_inv_eq_lift]
  simp

end CategoryTheory.Limits.biproduct
