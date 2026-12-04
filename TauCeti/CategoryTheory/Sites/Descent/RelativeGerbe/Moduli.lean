/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
public import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Sheafified isomorphism classes of relative gerbes

A relative gerbe induces a locally bijective map of presheaves of isomorphism classes.
On target representatives its image sieve is the local essential-image sieve. Equality of
image classes lifts locally by lifting an isomorphism of their representatives. Sheafification
therefore identifies the moduli sheaves of the source and target.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.imageSieve_moduliFunctorMap_moduliClass`: the image
  sieve on isomorphism classes is the native local essential-image sieve.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyInjective_moduliFunctorMap`: a relative gerbe
  is locally injective on the moduli presheaf.
* `CategoryTheory.Pseudofunctor.StrongTrans.moduliSheafIso`: the induced isomorphism of moduli
  sheaves.

## References

* Stacks Project, Tags 06NY and 06QD.
* Axiom Math, *Stacks*, `StacksFrontier.CategoryTheory.Sites.Gerbe.IsoClasses` proves the
  corresponding local bijectivity for categories fibred in groupoids.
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

/-- A relative gerbe is locally injective on the moduli presheaf. -/
instance isLocallyInjective_moduliFunctorMap [η.IsRelativeGerbe J] :
    Presheaf.IsLocallyInjective J η.moduliFunctorMap where
  equalizerSieve_mem {U} c d h := by
    obtain ⟨X, rfl⟩ := F.moduliClass_surjective U c
    obtain ⟨Y, rfl⟩ := F.moduliClass_surjective U d
    rw [moduliFunctorMap_app_moduliClass, moduliFunctorMap_app_moduliClass, moduliClass_eq_iff] at h
    obtain ⟨e⟩ := h
    obtain ⟨S, hS, hLift⟩ := IsRelativeGerbe.exists_covering_liftIso (η := η) (J := J) e
    refine J.superset_covering ?_ hS
    intro V f hf
    obtain ⟨e', -⟩ := hLift f hf
    rw [Presheaf.equalizerSieve_apply, moduliFunctor_map_moduliClass,
      moduliFunctor_map_moduliClass, moduliClass_eq_iff]
    exact ⟨e'⟩

/-- The map of moduli sheaves induced by a strong transformation. -/
noncomputable abbrev moduliSheafMap (J : GrothendieckTopology C) [HasWeakSheafify J (Type u')] :
    F.moduliSheaf J ⟶ G.moduliSheaf J :=
  (presheafToSheaf J _).map η.moduliFunctorMap

/-- Every relative gerbe induces an isomorphism on the moduli sheaves. -/
instance isIso_moduliSheafMap [HasWeakSheafify J (Type u')] [η.IsRelativeGerbe J] :
    IsIso (η.moduliSheafMap J) :=
  (J.W_iff _).1 (J.W_of_isLocallyBijective_type _)

/-- The isomorphism of moduli sheaves induced by a relative gerbe. -/
noncomputable def moduliSheafIso (J : GrothendieckTopology C) [HasWeakSheafify J (Type u')]
    [η.IsRelativeGerbe J] : F.moduliSheaf J ≅ G.moduliSheaf J :=
  asIso (η.moduliSheafMap J)

@[simp]
theorem moduliSheafIso_hom [HasWeakSheafify J (Type u')] [η.IsRelativeGerbe J] :
    (η.moduliSheafIso J).hom = η.moduliSheafMap J :=
  (rfl)

end StrongTrans

end CategoryTheory.Pseudofunctor
