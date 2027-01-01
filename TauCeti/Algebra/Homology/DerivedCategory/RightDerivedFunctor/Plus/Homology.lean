/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.Plus.Injective.Resolution
public import TauCeti.Algebra.Homology.DerivedCategory.Plus.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Plus.ShiftSequence
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.TStructure

/-!
# Cohomology of bounded below right derived functors of objects

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives. Mathlib's bounded below right derived functor
`F.rightDerivedFunctorPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D` needs only enough
injectives. Its cohomology on an object placed in degree `0` is the classical right derived
functor `RⁿF` of Mathlib's `CategoryTheory.Functor.rightDerived`, naturally in the object:
`Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)` (`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso`).
In degree zero the derived unit gives `F(X) ⟶ H⁰(RF⁺(X[0]))`
(`CategoryTheory.Functor.toRightDerivedPlusZero`).

For this, the injective resolutions of objects, extended by zero to complexes indexed by `ℤ`, form
a functor to the bounded below homotopy category (`TauCeti.injectiveResolutionsPlus`). After
localization it is identified with the single functor through the quasi-isomorphisms `X[0] ⟶ I`
(`TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh`, with components given by
`TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh_hom_app`), and the comparison map
`F(I) ⟶ RF⁺(I)` is an isomorphism on it because the terms of `I` are injective. The cohomology of
`F(I)` is then identified with `RⁿF(X)` as for the unbounded right derived functor
(`CategoryTheory.Functor.extendInjectiveResolutionsHomologyIso`); the comparison is described by
`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso_hom_app`. To compute it on a map into
`Hⁿ(RF⁺(X[0]))`, it is enough to know that map after the augmentation `X[0] ⟶ I`, as in
`CategoryTheory.Functor.comp_rightDerivedFunctorPlusHomologyIso_hom_app`.

In particular `RF⁺(X[0])` has no cohomology in degrees `> N` if `RᵠF(X) = 0` for `q > N`
(`CategoryTheory.Functor.isLE_rightDerivedFunctorPlus_obj_singleFunctor_obj`), and none in degrees
`< N` if `RᵠF(X) = 0` for `q < N`
(`CategoryTheory.Functor.isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj`). So if the right
derived functors of `F` at `X` vanish outside degree `a`, then `RF⁺(X[0])` is `RᵃF(X)` placed in
degree `a` (`CategoryTheory.Functor.rightDerivedFunctorPlusObjSingleIso`, described by
`CategoryTheory.Functor.rightDerivedFunctorPlusObjSingleIso_hom`), naturally in `X`
(`CategoryTheory.Functor.rightDerivedFunctorPlusObjSingleIso_hom_naturality`).

For an object `X` placed in degree `a`, the cohomology of `RF⁺(X[-a])` in degree `a + n` is `RⁿF(X)`
(`CategoryTheory.Functor.rightDerivedFunctorPlusSingleHomologyIso`).

The analogous comparison for the unbounded right derived functor, which needs K-injective
resolutions of all complexes, is `CategoryTheory.Functor.rightDerivedFunctorHomologyIso`.

The concentration and shift comparisons are adapted from Richard Eager’s unpublished Lean
formalization of Grassmannians.
-/

public section

noncomputable section

open CategoryTheory Category DerivedCategory Functor Limits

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

/-- The bounded below comparison on an object is the localized augmentation of its
chosen injective resolution followed by the inverse quotient comparison. -/
lemma singleFunctorPlusIsoInjectiveResolutionsPlusCompQh_hom_app (A : C) :
    (TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C).hom.app A =
      (injectiveResolution A).plusAugmentation ≫
        (Plus.quotientCompQhIso C).inv.app _ := by
  apply ObjectProperty.hom_ext
  rw [TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh_hom_app_hom,
    TauCeti.singleFunctorIsoInjectiveResolutionsCompQh_hom_app,
    ObjectProperty.FullSubcategory.comp_hom,
    Plus.quotientCompQhIso_inv_app_hom, InjectiveResolution.plusAugmentation_hom,
    singleFunctorIsoCompQ_hom_app, Category.id_comp]
  -- `(Plus.Q.obj K).obj` is `Q.obj K.obj` by definition, and similarly at the two ends.
  exact (quotientCompQhIso_inv_naturality (injectiveResolution A).ι').symm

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

/-- The identification `Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)` is natural in the functor `F`. -/
lemma rightDerivedFunctorPlusHomologyIso_hom_app_naturality_functor {F G : C ⥤ D} [F.Additive]
    [G.Additive] (τ : F ⟶ G) (n : ℕ) (X : C) :
    (Plus.homologyFunctor D n).map
        (τ.rightDerivedFunctorPlus.app ((Plus.singleFunctor C 0).obj X)) ≫
        (G.rightDerivedFunctorPlusHomologyIso n).hom.app X =
      (F.rightDerivedFunctorPlusHomologyIso n).hom.app X ≫ (NatTrans.rightDerived τ n).app X := by
  let I := (TauCeti.injectiveResolutionsPlus C).obj X
  let s := (TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C).hom.app X
  have h : τ.rightDerivedFunctorPlus.app ((Plus.singleFunctor C 0).obj X) ≫
        G.rightDerivedFunctorPlus.map s ≫
          CategoryTheory.inv (G.rightDerivedFunctorPlusUnith.app I) =
      (F.rightDerivedFunctorPlus.map s ≫
          CategoryTheory.inv (F.rightDerivedFunctorPlusUnith.app I)) ≫
        Plus.Qh.map (τ.mapHomotopyCategoryPlus.app I) := by
    rw [← NatTrans.naturality_assoc, Category.assoc]
    refine congrArg _ ?_
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact NatTrans.rightDerivedFunctorPlus_fach_app τ I
  have h' := ((Functor.map_comp _ _ _).symm.trans ((Plus.homologyFunctor D n).congr_map h)).trans
    (Functor.map_comp _ _ _)
  rw [rightDerivedFunctorPlusHomologyIso_hom_app, rightDerivedFunctorPlusHomologyIso_hom_app]
  -- paste this square with the one for `Hⁿ(F(I)) ≅ RⁿF(X)`; their common side is the map induced by
  -- `τ` on the cohomology of `I`, by definition of `Plus.homologyFunctor` and `Plus.Qh`
  exact ((CommSq.mk h'.symm).horiz_comp (CommSq.mk
    (extendInjectiveResolutionsHomologyIso_hom_app_naturality_functor τ n X).symm)).w.symm

/-- The map from `F(P)` to degree-zero cohomology of the bounded below derived image of
`P[0]` induced by the derived unit. -/
def toRightDerivedPlusZero (P : C) :
    F.obj P ⟶ (Plus.homologyFunctor D 0).obj
      (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj P)) :=
  (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj P)).inv ≫
    HomologicalComplex.homologyMap
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0 ≫
    (homologyFunctorFactors D 0).inv.app
      (F.mapCochainComplexPlus.obj (CochainComplex.Plus.single P 0)).obj ≫
    (Plus.homologyFunctor D 0).map
      (F.rightDerivedFunctorPlusUnit.app (CochainComplex.Plus.single P 0))

/-- If the map on `H⁰` induced by the derived unit at `P[0]`, followed by `f`, is `m ≫ t`, then
`F.toRightDerivedPlusZero P ≫ f` is the identification of `F(P)` with the degree-zero homology of
the termwise image of `P[0]`, followed by `m ≫ t`. -/
lemma toRightDerivedPlusZero_comp_eq_of_map_unit_comp_eq {P : C} {X Y : D}
    {f : (Plus.homologyFunctor D 0).obj
      (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj P)) ⟶ Y}
    {m : (Plus.homologyFunctor D 0).obj
      (Plus.Q.obj (F.mapCochainComplexPlus.obj (CochainComplex.Plus.single P 0))) ⟶ X}
    {t : X ⟶ Y}
    (hu : (Plus.homologyFunctor D 0).map
      (F.rightDerivedFunctorPlusUnit.app (CochainComplex.Plus.single P 0)) ≫ f = m ≫ t) :
    F.toRightDerivedPlusZero P ≫ f =
    (((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj P)).inv ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0) ≫
      (homologyFunctorFactors D 0).inv.app
        (F.mapCochainComplexPlus.obj (CochainComplex.Plus.single P 0)).obj ≫ m) ≫ t := by
  rw [toRightDerivedPlusZero]
  -- Reassociate. The sources of `m` and of the derived unit agree by definition of `⋙`.
  exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) ((assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((assoc _ _ _).trans (congrArg (_ ≫ ·) hu))))).trans
      ((assoc _ _ _).trans ((assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (assoc _ _ _))))).symm)

/-- The identification `Hⁿ(RF⁺(A[0])) ≅ RⁿF(A)` computed on the chosen injective resolution `I`
of `A`. Suppose that `g : X ⟶ Hⁿ(RF⁺(A[0]))`, followed by the map induced by the augmentation
`A[0] ⟶ I`, is `f : X ⟶ Hⁿ(F(I))` followed by the map induced by the derived unit
`F(I) ⟶ RF⁺(I)`. Then the identification sends `g` to `f` followed by the comparison of `Hⁿ(F(I))`
with `RⁿF(A)` through extension by zero from `ℕ` to `ℤ`. -/
lemma comp_rightDerivedFunctorPlusHomologyIso_hom_app {n : ℕ} {A : C} {X : D}
    (g : X ⟶ (Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj A)))
    (f : X ⟶ (Plus.homologyFunctor D n).obj (Plus.Q.obj
      (F.mapCochainComplexPlus.obj (injectiveResolution A).cochainComplexPlus)))
    (h : g ≫ (Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map (injectiveResolution A).plusAugmentation) =
      f ≫ (Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlusUnit.app (injectiveResolution A).cochainComplexPlus)) :
    g ≫ (F.rightDerivedFunctorPlusHomologyIso n).hom.app A =
      f ≫ (homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex _).obj (injectiveResolution A).cochainComplex) ≫
      (HomologicalComplex.mapExtendHomologyIso F (injectiveResolution A).cocomplex
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫
      (HomotopyCategory.homologyFunctorFactors D (.up ℕ) n).inv.app
        ((F.mapHomologicalComplex _).obj (injectiveResolution A).cocomplex) := by
  let I := injectiveResolution A
  let G := Plus.homologyFunctor D n
  let q := (Plus.quotientCompQhIso C).inv.app I.cochainComplexPlus
  let v := CategoryTheory.inv
    (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient C).obj I.cochainComplexPlus))
  have hv : G.map (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus) ≫
      G.map (F.rightDerivedFunctorPlus.map q) ≫ G.map v =
      G.map ((Plus.quotientCompQhIso D).inv.app
        (F.mapCochainComplexPlus.obj I.cochainComplexPlus)) := by
    rw [← G.map_comp, ← G.map_comp,
      rightDerivedFunctorPlusUnit_app_comp_map_quotientCompQhIso_inv_app_assoc, IsIso.hom_inv_id]
    -- The quotient of the mapped complex agrees with the mapped quotient by definition.
    exact congrArg G.map (comp_id _)
  have hg : g ≫ G.map (F.rightDerivedFunctorPlus.map (I.plusAugmentation ≫ q) ≫ v) =
      f ≫ G.map ((Plus.quotientCompQhIso D).inv.app
        (F.mapCochainComplexPlus.obj I.cochainComplexPlus)) := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, assoc, reassoc_of% h, hv]
  rw [rightDerivedFunctorPlusHomologyIso_hom_app,
    TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh_hom_app]
  -- `Plus.homologyFunctor D n` is `Plus.ι ⋙ homologyFunctor D n`, and the chosen resolution in
  -- the bounded below homotopy category is the quotient of `I.cochainComplexPlus`.
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ((assoc _ _ _).trans
    (congrArg (f ≫ ·)
      (F.map_quotientCompQhIso_inv_app_comp_extendInjectiveResolutionsHomologyIso_hom_app A n))))

/-- Naturality of the derived unit moves it from `P[0]` to an injective resolution `I` of `P`. -/
private lemma toRightDerivedPlusZero_comp_map_plusAugmentation {P : C}
    (I : InjectiveResolution P) :
    F.toRightDerivedPlusZero P ≫ (Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlus.map I.plusAugmentation) =
    (((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj P)).inv ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0) ≫
      (homologyFunctorFactors D 0).inv.app
        (F.mapCochainComplexPlus.obj (CochainComplex.Plus.single P 0)).obj ≫
      (Plus.homologyFunctor D 0).map (Plus.Q.map (F.mapCochainComplexPlus.map
        (ObjectProperty.homMk (X := CochainComplex.Plus.single P 0)
          (Y := I.cochainComplexPlus) I.ι')))) ≫
      (Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus) := by
  let G := Plus.homologyFunctor D 0
  let a := ObjectProperty.homMk (X := CochainComplex.Plus.single P 0)
    (Y := I.cochainComplexPlus) I.ι'
  have ha : I.plusAugmentation = Plus.Q.map a := by
    ext
    -- The underlying map of `Plus.Q.map a` is `Q.map a.hom`, and `a.hom` is `I.ι'`.
    exact I.plusAugmentation_hom
  have hu : G.map (F.rightDerivedFunctorPlusUnit.app (CochainComplex.Plus.single P 0)) ≫
      G.map (F.rightDerivedFunctorPlus.map I.plusAugmentation) =
      G.map (Plus.Q.map (F.mapCochainComplexPlus.map a)) ≫
        G.map (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus) := by
    rw [ha, ← G.map_comp, ← G.map_comp]
    -- Naturality is stated for the composite functors `F.mapCochainComplexPlus ⋙ Plus.Q` and
    -- `Plus.Q ⋙ F.rightDerivedFunctorPlus`.
    exact congrArg G.map (F.rightDerivedFunctorPlusUnit.naturality a).symm
  exact F.toRightDerivedPlusZero_comp_eq_of_map_unit_comp_eq hu

/-- The derived unit on a single object gives the classical degree-zero comparison under
the cohomology isomorphism for the bounded below right derived functor. The unbounded form is
`Functor.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit`. -/
@[reassoc (attr := simp)]
lemma toRightDerivedPlusZero_comp_rightDerivedFunctorPlusHomologyIso_hom_app
    (P : C) :
    F.toRightDerivedPlusZero P ≫ (F.rightDerivedFunctorPlusHomologyIso 0).hom.app P =
      F.toRightDerivedZero.app P := by
  let I := injectiveResolution P
  let a := ObjectProperty.homMk (X := CochainComplex.Plus.single P 0)
    (Y := I.cochainComplexPlus) I.ι'
  let G := Plus.homologyFunctor D 0
  let s := (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj P)).inv ≫
    HomologicalComplex.homologyMap
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0
  -- `G.obj (Plus.Q.obj K)` is `(homologyFunctor D 0).obj (Q.obj K.obj)` by definition.
  let w (K : CochainComplex.Plus D) : G.obj (Plus.Q.obj K) ≅ K.obj.homology 0 :=
    (homologyFunctorFactors D 0).app K.obj
  have hw {K L : CochainComplex.Plus D} (φ : K ⟶ L) :
      G.map (Plus.Q.map φ) ≫ (w L).hom = (w K).hom ≫ HomologicalComplex.homologyMap φ.hom 0 :=
    homologyFunctorFactors_hom_naturality φ.hom 0
  let f := s ≫ (w (F.mapCochainComplexPlus.obj (CochainComplex.Plus.single P 0))).inv ≫
    G.map (Plus.Q.map (F.mapCochainComplexPlus.map a))
  have h := F.toRightDerivedPlusZero_comp_map_plusAugmentation I
  have hf : f ≫ (w _).hom =
      s ≫ HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map I.ι') 0 := by
    simp only [f, assoc, hw, Iso.inv_hom_id_assoc]
    -- `(F.mapCochainComplexPlus.map a).hom` is `(F.mapHomologicalComplex _).map I.ι'`.
    rfl
  -- `(F.mapCochainComplexPlus.obj I.cochainComplexPlus).obj`, used in `hf`, is
  -- `(F.mapHomologicalComplex _).obj I.cochainComplex` by definition.
  refine (F.comp_rightDerivedFunctorPlusHomologyIso_hom_app (n := 0) _ f h).trans
    ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans ?_))
  -- This is the definition of `Functor.toRightDerivedZero`, computed with the chosen injective
  -- resolution of `P`.
  have hD : F.toRightDerivedZero.app P = I.toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀ _).hom ≫
      (HomotopyCategory.homologyFunctorFactors D (.up ℕ) 0).inv.app _ := rfl
  -- `F.mapCochainComplexSingleFunctor 0` is `HomologicalComplex.singleMapHomologicalComplex F _ 0`,
  -- and `I.cochainComplex`, where `I.ι'` ends, is `I.cocomplex.extend ComplexShape.embeddingUpNat`.
  have hc : HomologicalComplex.homologyMap (((F.mapCochainComplexSingleFunctor 0).inv.app P ≫
        (F.mapHomologicalComplex _).map I.ι') ≫
        (HomologicalComplex.mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom) 0 =
      HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0 ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map I.ι') 0 ≫
      HomologicalComplex.homologyMap
        (HomologicalComplex.mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom 0 :=
    (HomologicalComplex.homologyMap_comp _ _ 0).trans
      ((congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp _ _ 0)).trans (assoc _ _ _))
  rw [hD, ← F.singleObjHomologySelfIso_inv_homologyMap_extendHomologyIso_hom_assoc I, hc,
    HomologicalComplex.mapExtendHomologyIso_hom]
  simp only [s, assoc]
  -- `I.cochainComplex` is `I.cocomplex.extend ComplexShape.embeddingUpNat` by definition.
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) (assoc _ _ _)).trans (assoc _ _ _).symm))

/-- The inverse cohomology isomorphism carries the classical degree-zero comparison to
the map induced by the bounded below derived unit on a single object. -/
@[reassoc (attr := simp)]
lemma toRightDerivedZero_app_comp_rightDerivedFunctorPlusHomologyIso_inv_app
    (P : C) :
    F.toRightDerivedZero.app P ≫ (F.rightDerivedFunctorPlusHomologyIso 0).inv.app P =
      F.toRightDerivedPlusZero P := by
  rw [← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom,
    toRightDerivedPlusZero_comp_rightDerivedFunctorPlusHomologyIso_hom_app]

/-- The degree-zero map induced by the bounded below derived unit is natural in the object. -/
@[reassoc]
lemma toRightDerivedPlusZero_naturality {P Q : C} (g : P ⟶ Q) :
    F.map g ≫ F.toRightDerivedPlusZero Q =
      F.toRightDerivedPlusZero P ≫
        (Plus.homologyFunctor D 0).map (F.rightDerivedFunctorPlus.map
          ((Plus.singleFunctor C 0).map g)) := by
  have h : (Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map g)) ≫
      (F.rightDerivedFunctorPlusHomologyIso 0).hom.app Q =
      (F.rightDerivedFunctorPlusHomologyIso 0).hom.app P ≫ (F.rightDerived 0).map g := by
    simpa using (F.rightDerivedFunctorPlusHomologyIso 0).hom.naturality g
  apply (cancel_mono ((F.rightDerivedFunctorPlusHomologyIso 0).hom.app Q)).mp
  rw [assoc, toRightDerivedPlusZero_comp_rightDerivedFunctorPlusHomologyIso_hom_app,
    assoc, F.toRightDerivedZero.naturality, h,
    toRightDerivedPlusZero_comp_rightDerivedFunctorPlusHomologyIso_hom_app_assoc]

/-- If the classical right derived functors `RᵠF(X)` vanish for `q > N`, then `RF⁺(X[0])` has no
cohomology in degrees greater than `N`. -/
lemma isLE_rightDerivedFunctorPlus_obj_singleFunctor_obj {X : C} {N : ℕ}
    (h : ∀ q, N < q → IsZero ((F.rightDerived q).obj X)) :
    (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)).IsLE N :=
  (Plus.isLE_ι_obj_iff _ _).1 <| (isLE_iff _ _).2 fun q hq ↦ by
    lift q to ℕ using by omega
    exact (h q (by omega)).of_iso ((F.rightDerivedFunctorPlusHomologyIso q).app X)

/-- If the classical right derived functors `RᵠF(X)` vanish for `q < N`, then `RF⁺(X[0])` has no
cohomology in degrees less than `N`. -/
lemma isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj {X : C} {N : ℕ}
    (h : ∀ q < N, IsZero ((F.rightDerived q).obj X)) :
    (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)).IsGE N :=
  (Plus.isGE_ι_obj_iff _ _).1 <| (isGE_iff _ _).2 fun q hq ↦ by
    obtain hq' | hq' := lt_or_ge q 0
    · exact isZero_of_isGE _ 0 q hq'
    · lift q to ℕ using hq'
      exact (h q (by lia)).of_iso ((F.rightDerivedFunctorPlusHomologyIso q).app X)

/-- If the right derived functors of `F` at `X` vanish outside degree `a`, then `RF⁺(X[0])` is
`RᵃF(X)` placed in degree `a`. -/
def rightDerivedFunctorPlusObjSingleIso {X : C} {a : ℕ}
    (hX : ∀ q, q ≠ a → IsZero ((F.rightDerived q).obj X)) :
    F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X) ≅
      (Plus.singleFunctor D a).obj ((F.rightDerived a).obj X) :=
  have := F.isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj fun q hq ↦ hX q hq.ne
  have := F.isLE_rightDerivedFunctorPlus_obj_singleFunctor_obj fun q hq ↦ hX q hq.ne'
  Plus.isoSingleFunctorHomology _ a ≪≫
    (Plus.singleFunctor D a).mapIso ((F.rightDerivedFunctorPlusHomologyIso a).app X)

/-- The identification of `RF⁺(X[0])` with `RᵃF(X)` placed in degree `a` is the identification with
the cohomology in degree `a` (`DerivedCategory.Plus.isoSingleFunctorHomology`), followed by
`Hᵃ(RF⁺(X[0])) ≅ RᵃF(X)` (`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso`). -/
lemma rightDerivedFunctorPlusObjSingleIso_hom {X : C} {a : ℕ}
    (hX : ∀ q, q ≠ a → IsZero ((F.rightDerived q).obj X)) :
    have := F.isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj fun q hq ↦ hX q hq.ne
    have := F.isLE_rightDerivedFunctorPlus_obj_singleFunctor_obj fun q hq ↦ hX q hq.ne'
    (F.rightDerivedFunctorPlusObjSingleIso hX).hom =
      (Plus.isoSingleFunctorHomology _ a).hom ≫
        (Plus.singleFunctor D a).map ((F.rightDerivedFunctorPlusHomologyIso a).hom.app X) := by
  simp only [rightDerivedFunctorPlusObjSingleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]

/-- The identification of `RF⁺(X[0])` with `RᵃF(X)` placed in degree `a`
(`CategoryTheory.Functor.rightDerivedFunctorPlusObjSingleIso`) is natural in `X`. -/
@[reassoc]
lemma rightDerivedFunctorPlusObjSingleIso_hom_naturality {X Y : C} (f : X ⟶ Y) {a : ℕ}
    (hX : ∀ q, q ≠ a → IsZero ((F.rightDerived q).obj X))
    (hY : ∀ q, q ≠ a → IsZero ((F.rightDerived q).obj Y)) :
    F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map f) ≫
        (F.rightDerivedFunctorPlusObjSingleIso hY).hom =
      (F.rightDerivedFunctorPlusObjSingleIso hX).hom ≫
        (Plus.singleFunctor D a).map ((F.rightDerived a).map f) := by
  have := F.isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj fun q hq ↦ hX q hq.ne
  have := F.isLE_rightDerivedFunctorPlus_obj_singleFunctor_obj fun q hq ↦ hX q hq.ne'
  have h := (F.rightDerivedFunctorPlusHomologyIso a).hom.naturality f
  dsimp only [Functor.comp_map] at h
  simp only [rightDerivedFunctorPlusObjSingleIso_hom, Category.assoc,
    Plus.isoSingleFunctorHomology_hom_naturality_assoc, ← Functor.map_comp, h]

/-- The cohomology of `RF⁺` on an object `X` placed in degree `a`:
`Hᵐ(RF⁺(X[-a])) ≅ RⁿF(X)` for `m = a + n`, naturally in `X`. -/
def rightDerivedFunctorPlusSingleHomologyIso (a : ℤ) (n : ℕ) (m : ℤ) (h : a + n = m) :
    Plus.singleFunctor C a ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D m ≅
      F.rightDerived n :=
  isoWhiskerLeft (Plus.singleFunctor C a)
    ((F.rightDerivedFunctorPlus.compPlusHomologyFunctorShiftIso m).symm ≪≫
      ((F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D 0).shiftIso a n m h).symm ≪≫
      isoWhiskerLeft (shiftFunctor (Plus C) a)
        (F.rightDerivedFunctorPlus.compPlusHomologyFunctorShiftIso n)) ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight ((Plus.singleFunctors C).shiftIso a 0 a (by lia))
      (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n) ≪≫
    F.rightDerivedFunctorPlusHomologyIso n

/-- On an object `X`, the shifted comparison first shifts cohomology, then commutes the derived
functor with the shift, moves the single object to degree zero and applies the comparison
`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso` there. -/
lemma rightDerivedFunctorPlusSingleHomologyIso_hom_app (a : ℤ) (n : ℕ) (m : ℤ)
    (h : a + n = m) (X : C) :
    (F.rightDerivedFunctorPlusSingleHomologyIso a n m h).hom.app X =
      ((Plus.homologyFunctor D 0).shiftIso a n m h).inv.app
          (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C a).obj X)) ≫
        (Plus.homologyFunctor D n).map ((F.rightDerivedFunctorPlus.commShiftIso a).inv.app
          ((Plus.singleFunctor C a).obj X)) ≫
        (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map
          (((Plus.singleFunctors C).shiftIso a 0 a (by lia)).hom.app X)) ≫
        (F.rightDerivedFunctorPlusHomologyIso n).hom.app X := by
  simp only [rightDerivedFunctorPlusSingleHomologyIso, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app, NatTrans.comp_app,
    associator_inv_app, compPlusHomologyFunctorShiftIso_hom_app,
    compPlusHomologyFunctorShiftIso_inv_app, Category.id_comp]
  rw [shiftIso, ShiftSequence.leftComp_shiftIso (Iso.refl
    (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D 0)) ℤ]
  simp only [Iso.trans_inv, Iso.symm_inv, isoWhiskerLeft_inv, isoWhiskerRight_inv,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app,
    associator_hom_app, Category.comp_id, Category.id_comp, Category.assoc]
  -- The components of the shift isomorphism are identities, and `((H⁰).shift n).map` is `Hⁿ.map` by
  -- definition.
  exact (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (Category.assoc _ _ _)

end CategoryTheory.Functor
