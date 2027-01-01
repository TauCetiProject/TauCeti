/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-!
# Moduli sheaves of category-valued pseudofunctors

The moduli sheaf is the sheafification of the presheaf of fibre isomorphism classes. On
target representatives the image sieve of the moduli presheaf map agrees with the local
essential-image sieve. Consequently the moduli presheaf map is locally surjective precisely
when the strong transformation is locally essentially surjective.

## Main declarations

* `CategoryTheory.Pseudofunctor.moduliSheaf`: the sheafified moduli presheaf.
* `CategoryTheory.Pseudofunctor.StrongTrans.moduliSheafMap`: the induced map of moduli sheaves.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallySurjective_moduliFunctorMap_iff`: the
  characterization of local essential surjectivity on isomorphism classes.

## References

* [Stacks Project, Tag 06QD](https://stacks.math.columbia.edu/tag/06QD).
* The passage from local essential surjectivity to local surjectivity on classes adapts
  [Axiom Math's `isLocallySurjective_isoClassMap`](https://github.com/AxiomMath/Stacks/blob/ea58435651f8d008abd1b5ec5e534e75a56957bb/StacksFrontier/CategoryTheory/Sites/Gerbe/IsoClasses.lean#L130).
-/

public section

open CategoryTheory Opposite Bicategory

universe u v u' v'

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C]

/-- The moduli sheaf of a pseudofunctor is the sheafification of its presheaf of fibre
isomorphism classes. -/
noncomputable abbrev moduliSheaf (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (J : GrothendieckTopology C) [HasWeakSheafify J (Type u')] : Sheaf J (Type u') :=
  (presheafToSheaf J _).obj F.moduliFunctor

namespace StrongTrans

variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (η : StrongTrans F G)
  {J : GrothendieckTopology C}

/-- The arrows where the class of `y` is in the image are exactly those where `y` lifts up to
an isomorphism. -/
theorem imageSieve_moduliFunctorMap_moduliClass {U : C} (y : G.obj (.mk (op U))) :
    Presheaf.imageSieve η.moduliFunctorMap (G.moduliClass y) = η.localImageSieve y := by
  ext V f
  rw [Presheaf.imageSieve_apply, η.mem_localImageSieve_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := F.moduliClass_surjective _ c
    rw [moduliFunctorMap_app_moduliClass, moduliFunctor_map_moduliClass, moduliClass_eq_iff] at hc
    exact ⟨x, hc⟩
  · rintro ⟨x, hx⟩
    refine ⟨F.moduliClass x, ?_⟩
    rw [moduliFunctorMap_app_moduliClass, moduliFunctor_map_moduliClass, moduliClass_eq_iff]
    exact hx

/-- A locally essentially surjective strong transformation is locally surjective on the
moduli presheaf. -/
instance isLocallySurjective_moduliFunctorMap [η.IsLocallyEssSurj J] :
    Presheaf.IsLocallySurjective J η.moduliFunctorMap where
  imageSieve_mem {U} c := by
    obtain ⟨y, rfl⟩ := G.moduliClass_surjective (op U) c
    rw [imageSieve_moduliFunctorMap_moduliClass]
    exact η.localImageSieve_mem J y

/-- Local surjectivity on isomorphism classes detects local essential surjectivity. -/
theorem isLocallySurjective_moduliFunctorMap_iff :
    Presheaf.IsLocallySurjective J η.moduliFunctorMap ↔ η.IsLocallyEssSurj J := by
  constructor
  · intro h
    refine η.isLocallyEssSurj_iff_localImageSieve_mem.mpr fun {_} y => ?_
    rw [← imageSieve_moduliFunctorMap_moduliClass]
    exact h.imageSieve_mem _
  · intro h
    infer_instance

/-- The map of moduli sheaves induced by a strong transformation. -/
noncomputable abbrev moduliSheafMap (J : GrothendieckTopology C) [HasWeakSheafify J (Type u')] :
    F.moduliSheaf J ⟶ G.moduliSheaf J :=
  (presheafToSheaf J _).map η.moduliFunctorMap

/-- The map of moduli sheaves sends the sheafified class of an object to the sheafified class of its
image. -/
@[simp]
lemma moduliSheafMap_hom_app_toSheafify_moduliClass [HasWeakSheafify J (Type u')] {U : Cᵒᵖ}
    (x : F.obj (.mk U)) :
    (η.moduliSheafMap J).hom.app U ((toSheafify J F.moduliFunctor).app U (F.moduliClass x)) =
      (toSheafify J G.moduliFunctor).app U
        (G.moduliClass ((η.app (.mk U)).toFunctor.obj x)) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality J η.moduliFunctorMap) U) (F.moduliClass x)
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply,
    moduliFunctorMap_app_moduliClass] at h
  exact h.symm

end StrongTrans

end CategoryTheory.Pseudofunctor
