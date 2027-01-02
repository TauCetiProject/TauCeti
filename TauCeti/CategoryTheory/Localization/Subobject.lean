/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import TauCeti.CategoryTheory.Subobject.Functor

/-!
# Subobjects in a localization

Let `F : C ⥤ D` be the localization functor of a class of morphisms with a calculus of right
fractions. If `F` preserves monomorphisms, it induces maps on subobjects, by
`CategoryTheory.Functor.mapSubobject`. This file gives conditions under which these maps are
surjective. The quotient functor of an abelian category by a Serre class satisfies them.

## Main results

* `CategoryTheory.Functor.mapSubobject_surjective_of_isLocalization`: every subobject of `F.obj X`
  comes from a subobject of `X`, if `F` also preserves epimorphisms, with balanced target, and
  morphisms of the source map onto their images by epimorphisms.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.PreservesMonomorphisms] (X : C)

/-- Let `F` be the localization functor of a class of morphisms with a calculus of right fractions.
If `F` preserves monomorphisms and epimorphisms, with balanced target, and each morphism of the
source maps onto its image by an epimorphism, then every subobject of `F.obj X` is the image of a
subobject of `X`. -/
theorem mapSubobject_surjective_of_isLocalization [F.PreservesEpimorphisms] [Balanced D]
    [HasImages C] [∀ {A B : C} (g : A ⟶ B), Epi (factorThruImage g)] (W : MorphismProperty C)
    [W.HasRightCalculusOfFractions] [F.IsLocalization W] :
    Function.Surjective (F.mapSubobject X) := fun K ↦ by
  have := Localization.essSurj F W
  let e := F.objObjPreimageIso (K : D)
  -- Write the inclusion of `K` as a right fraction, and take the image of its numerator.
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction F W (e.hom ≫ K.arrow)
  have := Localization.inverts F W φ.s φ.hs
  have h : F.map φ.f = (F.map φ.s ≫ e.hom) ≫ K.arrow := by
    rw [Category.assoc, hφ, φ.map_s_comp_map]
  have : Mono (F.map φ.f) := h ▸ mono_comp _ _
  refine ⟨imageSubobject φ.f, ?_⟩
  rw [mapSubobject_imageSubobject, imageSubobject_mono]
  exact Subobject.mk_eq_of_comm _ (asIso (F.map φ.s ≫ e.hom)) h.symm

end CategoryTheory.Functor
