/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology

/-!
# Cohomology of bounded below right derived functors of objects

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives. Mathlib's bounded below right derived functor
`F.rightDerivedFunctorPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D` needs only enough
injectives. Its cohomology on an object placed in degree `0` is the classical right derived
functor `RⁿF` of Mathlib's `CategoryTheory.Functor.rightDerived`, naturally in the object:
`Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)` (`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso`).

For this, the injective resolutions of objects, extended by zero to complexes indexed by `ℤ`, form
a functor to the bounded below homotopy category (`TauCeti.injectiveResolutionsPlus`). After
localization it is identified with the single functor through the quasi-isomorphisms `X[0] ⟶ I`
(`TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh`), and the comparison map
`F(I) ⟶ RF⁺(I)` is an isomorphism on it because the terms of `I` are injective. The cohomology of
`F(I)` is then identified with `RⁿF(X)` as for the unbounded right derived functor
(`CategoryTheory.Functor.extendInjectiveResolutionsHomologyIso`); the comparison is described by
`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso_hom_app`.

The analogous comparison for the unbounded right derived functor, which needs K-injective
resolutions of all complexes, is `CategoryTheory.Functor.rightDerivedFunctorHomologyIso`.
-/

@[expose] public section

noncomputable section

open CategoryTheory DerivedCategory Functor

universe w w' v v' u u'

namespace TauCeti

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

variable (C) in
/-- The injective resolutions of objects, extended by zero to complexes indexed by `ℤ`, as a
functor to the bounded below homotopy category. -/
def injectiveResolutionsPlus : C ⥤ HomotopyCategory.Plus C :=
  (HomotopyCategory.plus C).lift
    (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C)
    (fun X ↦ (HomotopyCategory.plus_quotient_obj_iff _).2
      ⟨0, inferInstanceAs ((injectiveResolution X).cochainComplex.IsStrictlyGE 0)⟩)

/-- The functor `TauCeti.injectiveResolutionsPlus C` is induced by the injective resolutions,
extended by zero to complexes indexed by `ℤ`. -/
def injectiveResolutionsPlusCompιIso :
    injectiveResolutionsPlus C ⋙ HomotopyCategory.Plus.ι C ≅
      injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
lemma injectiveResolutionsPlusCompιIso_hom_app (X : C) :
    (injectiveResolutionsPlusCompιIso (C := C)).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
lemma injectiveResolutionsPlusCompιIso_inv_app (X : C) :
    (injectiveResolutionsPlusCompιIso (C := C)).inv.app X = 𝟙 _ :=
  (rfl)

/-- The terms of the injective resolutions are injective. -/
instance (X : C) (n : ℤ) : Injective (((injectiveResolutionsPlus C).obj X).obj.as.X n) :=
  inferInstanceAs (Injective ((injectiveResolution X).cochainComplex.X n))

variable [HasDerivedCategory.{w} C]

variable (C) in
/-- In the bounded below derived category, an object `X` placed in degree `0` is identified with
its injective resolution, naturally in `X`, through the quasi-isomorphism `X[0] ⟶ I`. -/
def singleFunctorPlusIsoInjectiveResolutionsPlusCompQh :
    Plus.singleFunctor C 0 ≅ injectiveResolutionsPlus C ⋙ Plus.Qh :=
  ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.whiskeringRight C).preimageIso
    (Plus.singleFunctorιIso C 0 ≪≫ singleFunctorIsoInjectiveResolutionsCompQh C ≪≫
      isoWhiskerRight (injectiveResolutionsPlusCompιIso (C := C)).symm Qh ≪≫
      isoWhiskerLeft (injectiveResolutionsPlus C) (Plus.QhCompιIsoιCompQh C).symm)

/-- In the derived category, the identification of `X[0]` with its injective resolution in the
bounded below derived category is `TauCeti.singleFunctorIsoInjectiveResolutionsCompQh`. -/
lemma singleFunctorPlusIsoInjectiveResolutionsPlusCompQh_hom_app_hom (X : C) :
    ((singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C).hom.app X).hom =
      (singleFunctorIsoInjectiveResolutionsCompQh C).hom.app X := by
  -- The preimage under the inclusion of `DerivedCategory.Plus C` is the underlying morphism, and
  -- the other isomorphisms in the definition are identities.
  change 𝟙 _ ≫ (singleFunctorIsoInjectiveResolutionsCompQh C).hom.app X ≫ Qh.map (𝟙 _) ≫ 𝟙 _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact Category.comp_id _

end

end TauCeti

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]

/-- The comparison `F(I) ⟶ RF⁺(I)` is an isomorphism on injective resolutions, since their terms
are injective. -/
instance : IsIso (whiskerLeft (TauCeti.injectiveResolutionsPlus C)
    F.rightDerivedFunctorPlusUnith) :=
  have (X : C) : IsIso ((whiskerLeft (TauCeti.injectiveResolutionsPlus C)
      F.rightDerivedFunctorPlusUnith).app X) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnith.app _))
  NatIso.isIso_of_isIso_app _

/-- The cohomology of the bounded below right derived functor `RF⁺` on an object `X` placed in
degree `0` is the classical right derived functor: `Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)`, naturally in `X`. -/
def rightDerivedFunctorPlusHomologyIso (n : ℕ) :
    Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n ≅
      F.rightDerived n :=
  isoWhiskerRight (TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C)
      (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n) ≪≫
    isoWhiskerRight (asIso (whiskerLeft (TauCeti.injectiveResolutionsPlus C)
      F.rightDerivedFunctorPlusUnith)).symm (Plus.homologyFunctor D n) ≪≫
    isoWhiskerLeft (TauCeti.injectiveResolutionsPlus C ⋙ F.mapHomotopyCategoryPlus)
      (isoWhiskerRight (Plus.QhCompιIsoιCompQh D) (homologyFunctor D n)) ≪≫
    isoWhiskerLeft (TauCeti.injectiveResolutionsPlus C)
      (isoWhiskerRight F.mapHomotopyCategoryPlusCompι (Qh ⋙ homologyFunctor D n)) ≪≫
    isoWhiskerRight (TauCeti.injectiveResolutionsPlusCompιIso (C := C))
      (F.mapHomotopyCategory _ ⋙ Qh ⋙ homologyFunctor D n) ≪≫
    F.extendInjectiveResolutionsHomologyIso n

/-- The identification `Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)` is the map induced on `Hⁿ` by `RF⁺` applied to
the identification of `X[0]` with the injective resolution `I` of `X`
(`TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh`), followed by the inverse of the
comparison `F(I) ⟶ RF⁺(I)` and by the identification of the cohomology of `F(I)` with `RⁿF(X)`
(`CategoryTheory.Functor.extendInjectiveResolutionsHomologyIso`). -/
lemma rightDerivedFunctorPlusHomologyIso_hom_app (n : ℕ) (X : C) :
    (F.rightDerivedFunctorPlusHomologyIso n).hom.app X =
      (Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          ((TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C).hom.app X) ≫
          CategoryTheory.inv
            (F.rightDerivedFunctorPlusUnith.app ((TauCeti.injectiveResolutionsPlus C).obj X))) ≫
      (F.extendInjectiveResolutionsHomologyIso n).hom.app X := by
  -- `Plus.homologyFunctor D n` is `Plus.ι ⋙ homologyFunctor D n` by definition, and the
  -- isomorphisms between the two composites of inclusions and localizations are identities.
  change (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map
      ((TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C).hom.app X)) ≫
    (Plus.homologyFunctor D n).map ((asIso (whiskerLeft (TauCeti.injectiveResolutionsPlus C)
      F.rightDerivedFunctorPlusUnith)).inv.app X) ≫
    (homologyFunctor D n).map (𝟙 _) ≫ (homologyFunctor D n).map (Qh.map (𝟙 _)) ≫
    (homologyFunctor D n).map (Qh.map ((F.mapHomotopyCategory _).map (𝟙 _))) ≫
    (F.extendInjectiveResolutionsHomologyIso n).hom.app X = _
  have h : (homologyFunctor D n).map (𝟙 _) ≫ (homologyFunctor D n).map (Qh.map (𝟙 _)) ≫
      (homologyFunctor D n).map (Qh.map
        ((F.mapHomotopyCategory _).map (𝟙 ((TauCeti.injectiveResolutionsPlus C).obj X).obj))) ≫
        (F.extendInjectiveResolutionsHomologyIso n).hom.app X =
      (F.extendInjectiveResolutionsHomologyIso n).hom.app X := by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    exact Category.id_comp _
  rw [asIso_inv, NatIso.isIso_inv_app, Functor.map_comp]
  exact (congrArg (fun t ↦ _ ≫ _ ≫ t) h).trans (Category.assoc _ _ _).symm

end CategoryTheory.Functor
