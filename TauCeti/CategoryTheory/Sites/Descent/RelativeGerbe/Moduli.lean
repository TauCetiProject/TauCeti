/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Moduli
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
public import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Sheafified isomorphism classes of relative gerbes

A relative gerbe induces a locally bijective map of presheaves of isomorphism classes.
Equality of image classes lifts locally by lifting an isomorphism of their representatives.
Sheafification therefore identifies the moduli sheaves of the source and target.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyInjective_moduliFunctorMap`: a relative gerbe
  is locally injective on the moduli presheaf.
* `CategoryTheory.Pseudofunctor.StrongTrans.moduliSheafIso`: the induced isomorphism of moduli
  sheaves.

## References

* Stacks Project, Tags 06NY and 06QD.
* The local injectivity and surjectivity argument adapts the proof for categories fibred in
  groupoids in
  [Axiom Math's Stacks development, IsoClasses](https://github.com/AxiomMath/Stacks/blob/ea58435651f8d008abd1b5ec5e534e75a56957bb/StacksFrontier/CategoryTheory/Sites/Gerbe/IsoClasses.lean#L130)
-/

public section

open CategoryTheory Opposite Bicategory

universe u v u' v'

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C]

namespace StrongTrans

variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (η : StrongTrans F G)
  {J : GrothendieckTopology C}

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
