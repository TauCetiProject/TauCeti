/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily

/-!
# Morphisms determined by their composites back to the source

In a category with a split simple family (`TauCeti.IsSplitSimpleFamily`), a morphism `X ⟶ Z` is
determined by its composites with the morphisms `Z ⟶ X`. In other words, the composition pairing
`(X ⟶ Z) × (Z ⟶ X) → (X ⟶ X)` separates the morphisms `X ⟶ Z`. The category need not be abelian.
For semisimple objects of a preadditive category with kernels this is
`CategoryTheory.IsSemisimpleObject.hom_ext_of_forall_comp_eq`.

## Main results

* `TauCeti.IsSplitSimpleFamily.hom_ext_of_forall_comp_eq`: equal composites with all morphisms
  `Z ⟶ X` imply equality.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type*} [CommSemiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)

include hS

/-- In a category with a split simple family, a morphism `X ⟶ Z` is determined by its composites
with the morphisms `Z ⟶ X`. -/
theorem hom_ext_of_forall_comp_eq {X Z : C} {a b : X ⟶ Z}
    (h : ∀ m : Z ⟶ X, a ≫ m = b ≫ m) : a = b := by
  -- Compare `a` and `b` on each summand `S (i k)` of `X`, with inclusion `q`.
  obtain ⟨κ, _, i, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  rw [← cancel_epi e.inv]
  refine biproduct.hom_ext' _ _ fun k ↦ ?_
  obtain ⟨_, _, _, -, v, -⟩ := hS.exists_dual_bases (i k) Z
  refine hS.hom_ext_of_basis v fun l ↦ ?_
  let q : S (i k) ⟶ X := biproduct.ι (fun k ↦ S (i k)) k ≫ e.inv
  have : Mono q := mono_comp _ _
  apply (cancel_mono q).mp
  simpa only [q, Category.assoc] using q ≫= h (v l ≫ q)

end TauCeti.IsSplitSimpleFamily
