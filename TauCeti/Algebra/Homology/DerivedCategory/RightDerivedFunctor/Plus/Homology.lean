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
`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso_hom_app`. In particular `RF⁺(X[0])` has
no cohomology in negative degrees
(`CategoryTheory.Functor.isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj`), and none in degrees
`> N` if `RᵠF(X) = 0` for `q > N`
(`CategoryTheory.Functor.isLE_rightDerivedFunctorPlus_obj_singleFunctor_obj`).

The analogous comparison for the unbounded right derived functor, which needs K-injective
resolutions of all complexes, is `CategoryTheory.Functor.rightDerivedFunctorHomologyIso`.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Functor

universe w w' v v' u u'

namespace TauCeti

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

variable (C) in
/-- The injective resolutions of objects, extended by zero to complexes indexed by `ℤ`, as a
functor to the bounded below homotopy category.

Its body is exposed because the statements below identify its values with the extended injective
resolutions by definition. -/
@[expose] def injectiveResolutionsPlus : C ⥤ HomotopyCategory.Plus C :=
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
  -- The target of this isomorphism is by definition
  -- `(injectiveResolutionsPlus C ⋙ Plus.Qh) ⋙ Plus.ι`: the isomorphisms
  -- `TauCeti.injectiveResolutionsPlusCompιIso` and `Plus.QhCompιIsoιCompQh` relating them are
  -- identities.
  fullyFaithfulCancelRight Plus.ι
    (Plus.singleFunctorιIso C 0 ≪≫ singleFunctorIsoInjectiveResolutionsCompQh C)

/-- In the derived category, the identification of `X[0]` with its injective resolution in the
bounded below derived category is `TauCeti.singleFunctorIsoInjectiveResolutionsCompQh`. -/
lemma singleFunctorPlusIsoInjectiveResolutionsPlusCompQh_hom_app_hom (X : C) :
    ((singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C).hom.app X).hom =
      (singleFunctorIsoInjectiveResolutionsCompQh C).hom.app X := by
  rw [singleFunctorPlusIsoInjectiveResolutionsPlusCompQh, fullyFaithfulCancelRight_hom_app,
    ← ObjectProperty.ι_map, Functor.map_preimage]
  -- The first isomorphism, `Plus.singleFunctorιIso C 0`, is the identity.
  exact Category.id_comp _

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
    -- The target of the previous isomorphism is by definition the source of this one:
    -- `Plus.homologyFunctor D n` is `Plus.ι ⋙ homologyFunctor D n`, and the isomorphisms
    -- `Plus.QhCompιIsoιCompQh`, `mapHomotopyCategoryPlusCompι` and
    -- `TauCeti.injectiveResolutionsPlusCompιIso` relating the remaining functors are identities.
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
  simp only [← whiskerLeft_app, ← NatIso.isIso_inv_app, Functor.map_comp]
  -- The components of the whiskered isomorphisms in the definition evaluate by definition.
  exact (Category.assoc _ _ _).symm

/-- `RF⁺(X[0])` has no cohomology in negative degrees: up to isomorphism it is `F` applied to an
injective resolution of `X`, which vanishes in negative degrees. -/
instance isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj (X : C) :
    (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)).IsGE 0 := by
  rw [← Plus.isGE_ι_obj_iff]
  let K := (TauCeti.injectiveResolutionsPlus C).obj X
  let M := (F.mapHomologicalComplex _).obj (injectiveResolution X).cochainComplex
  have : CochainComplex.IsStrictlyGE M 0 := (CochainComplex.isStrictlyGE_iff M 0).2 fun j hj ↦
    F.map_isZero ((injectiveResolution X).cochainComplex.isZero_of_isStrictlyGE 0 j hj)
  -- `Plus.ι (Plus.Qh (F K))` is by definition `Qh` applied to the quotient of `M`, and `RF⁺` is
  -- computed on the injective resolution `K` by `F K`.
  have : (Plus.ι.obj ((F.mapHomotopyCategoryPlus ⋙ Plus.Qh).obj K)).IsGE 0 :=
    TStructure.t.isGE_of_iso ((quotientCompQhIso D).app M).symm 0
  exact TStructure.t.isGE_of_iso (Plus.ι.mapIso
    ((asIso (F.rightDerivedFunctorPlusUnith.app K)) ≪≫ F.rightDerivedFunctorPlus.mapIso
      ((TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C).app X).symm)) 0

/-- If the classical right derived functors `RᵠF(X)` vanish for `q > N`, then `RF⁺(X[0])` has no
cohomology in degrees greater than `N`. -/
lemma isLE_rightDerivedFunctorPlus_obj_singleFunctor_obj {X : C} {N : ℕ}
    (h : ∀ q, N < q → Limits.IsZero ((F.rightDerived q).obj X)) :
    (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)).IsLE N :=
  (Plus.isLE_ι_obj_iff _ _).1 <| (isLE_iff _ _).2 fun q hq ↦ by
    lift q to ℕ using by omega
    exact (h q (by omega)).of_iso ((F.rightDerivedFunctorPlusHomologyIso q).app X)

end CategoryTheory.Functor
