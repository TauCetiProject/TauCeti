/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
public import TauCeti.Algebra.Homology.Functor.Extend

/-!
# Cohomology of unbounded right derived functors of objects

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has injective
resolutions of objects and K-injective replacements of unbounded complexes. For an object `X` of
`C`, the K-injective replacement of `X[0]` is an injective resolution of `X`, viewed as a complex
indexed by `ℤ` (`TauCeti.singleFunctorCompKInjectiveReplacementIso`). Consequently the cohomology
sheaves of the unbounded right derived functor `F.rightDerivedFunctor` on `X[0]` are the classical
right derived functors `RⁿF` of Mathlib's `CategoryTheory.Functor.rightDerived`, naturally in `X`:
`Hⁿ(RF(X[0])) ≅ RⁿF(X)` for every `n : ℕ` (`CategoryTheory.Functor.rightDerivedFunctorHomologyIso`).

The comparison goes through Mathlib's `CategoryTheory.InjectiveResolution.cochainComplex`, the
extension by zero of an injective resolution along `ComplexShape.embeddingUpNat`, with its
quasi-isomorphism `CategoryTheory.InjectiveResolution.ι'` from `X[0]`
(`CategoryTheory.Functor.rightDerivedFunctorHomologyIso_hom_app`). In degree `0`, Mathlib's
canonical map `F(X) ⟶ R⁰F(X)` is the map induced on `H⁰` by the comparison `F(X)[0] ⟶ RF(X[0])`
(`toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit`).

## References

* [Stacks Project, Lemma 13.31.7 (Tag 070K)](https://stacks.math.columbia.edu/tag/070K): a right
  derived functor computed by K-injective complexes takes the value `F(I)` on a K-injective `I`.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Functor

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

namespace TauCeti

/-- The quasi-isomorphisms `X[0] ⟶ I` into injective resolutions, extended by zero to complexes
indexed by `ℤ`, as a natural transformation of functors to the homotopy category. -/
def singleToInjectiveResolutions :
    CochainComplex.singleFunctor C 0 ⋙ HomotopyCategory.quotient C (.up ℤ) ⟶
      injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C where
  app X := (HomotopyCategory.quotient C _).map (injectiveResolution X).ι'
  naturality X Y f := by
    let φ : (injectiveResolution X).Hom (injectiveResolution Y) f :=
      ⟨InjectiveResolution.desc f _ _,
        (InjectiveResolution.desc_commutes_zero f _ _).trans (by simp)⟩
    -- By definition, `injectiveResolutions C` sends `f` to the class of its lift
    -- `InjectiveResolution.desc`, and `extendHomotopyFunctor` is induced by `extendMap`.
    have h : (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C).map f =
        (HomotopyCategory.quotient C _).map φ.hom' := rfl
    rw [Functor.comp_map, h]
    exact ((HomotopyCategory.quotient C _).map_comp _ _).symm.trans
      ((congrArg (HomotopyCategory.quotient C _).map φ.ι'_comp_hom'.symm).trans
        ((HomotopyCategory.quotient C _).map_comp _ _))

lemma singleToInjectiveResolutions_app (X : C) :
    (singleToInjectiveResolutions (C := C)).app X =
      (HomotopyCategory.quotient C _).map (injectiveResolution X).ι' :=
  (rfl)

instance (X : C) : CochainComplex.IsKInjective
    ((injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C).obj X).as :=
  CochainComplex.isKInjective_of_injective (injectiveResolution X).cochainComplex 0

variable [HasDerivedCategory.{w} C]

/-- The maps `X[0] ⟶ I` into injective resolutions are quasi-isomorphisms. -/
instance (X : C) : IsIso (Qh.map ((singleToInjectiveResolutions (C := C)).app X)) :=
  (isIso_Qh_map_iff _).2 ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
    (inferInstanceAs (QuasiIso (injectiveResolution X).ι')))

instance : IsIso (whiskerRight (singleToInjectiveResolutions (C := C)) Qh) :=
  have (X : C) : IsIso ((whiskerRight (singleToInjectiveResolutions (C := C)) Qh).app X) :=
    inferInstanceAs (IsIso (Qh.map _))
  NatIso.isIso_of_isIso_app _

variable [HasKInjectiveResolutions C]

instance : IsIso (whiskerLeft
    (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C)
    (kInjectiveReplacementAdjunction C).unit) :=
  have (X : C) : IsIso ((whiskerLeft
      (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C)
      (kInjectiveReplacementAdjunction C).unit).app X) :=
    inferInstanceAs (IsIso ((kInjectiveReplacementAdjunction C).unit.app _))
  NatIso.isIso_of_isIso_app _

variable (C) in
/-- The K-injective replacement of an object `X` placed in degree `0` is an injective resolution of
`X`, extended by zero to a complex indexed by `ℤ`: this holds naturally in `X`, in the homotopy
category. -/
def singleFunctorCompKInjectiveReplacementIso :
    singleFunctor C 0 ⋙ kInjectiveReplacement C ≅
      injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C :=
  isoWhiskerRight
      (singleFunctorIsoCompQ C 0 ≪≫ isoWhiskerLeft _ (quotientCompQhIso C).symm ≪≫
        asIso (whiskerRight singleToInjectiveResolutions Qh)) _ ≪≫
    (asIso (whiskerLeft _ (kInjectiveReplacementAdjunction C).unit)).symm

end TauCeti

namespace CategoryTheory.Functor

variable [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The total right derived functor of an additive functor sends an object placed in degree
zero to a complex in `D^{≥0}`: its cohomology vanishes in negative degrees. -/
lemma isGE_rightDerivedFunctor_obj_singleFunctor_obj (X : C) :
    (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)).IsGE 0 := by
  let I := (injectiveResolution X).cochainComplex
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  let e : (singleFunctor C 0).obj X ≅ Q.obj I :=
    (singleFunctorIsoCompQ C 0).app X ≪≫ asIso (Q.map (injectiveResolution X).ι')
  exact TStructure.t.isGE_of_iso
    (F.rightDerivedFunctor.mapIso e ≪≫ F.rightDerivedFunctorObjIso I).symm 0

/-- The cohomology of the unbounded right derived functor `RF` on an object `X` placed in degree
`0` is the classical right derived functor: `Hⁿ(RF(X[0])) ≅ RⁿF(X)`, naturally in `X`. -/
def rightDerivedFunctorHomologyIso (n : ℕ) :
    singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ homologyFunctor D n ≅ F.rightDerived n :=
  isoWhiskerLeft (singleFunctor C 0)
      (isoWhiskerRight F.rightDerivedFunctorIsoKInjectiveReplacement (homologyFunctor D n)) ≪≫
    isoWhiskerRight (TauCeti.singleFunctorCompKInjectiveReplacementIso C)
      (F.mapHomotopyCategory _ ⋙ Qh ⋙ homologyFunctor D n) ≪≫
    isoWhiskerLeft (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C ⋙
      F.mapHomotopyCategory _) (homologyFunctorFactorsh D n) ≪≫
    isoWhiskerLeft (injectiveResolutions C)
      (isoWhiskerRight (F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat)
          (HomotopyCategory.homologyFunctor D _ n) ≪≫
        isoWhiskerLeft (F.mapHomotopyCategory _)
          (ComplexShape.embeddingUpNat.extendHomotopyFunctorCompHomologyFunctorIso D (j := n) rfl))

/-- The identification `Hⁿ(RF(X[0])) ≅ RⁿF(X)` is the map induced on `Hⁿ` by the identification
of the K-injective replacement of `X[0]` with the injective resolution of `X`
(`TauCeti.singleFunctorCompKInjectiveReplacementIso`), followed by the comparisons of cohomology
in the derived category, in the homotopy category and along the extension of complexes indexed
by `ℕ` to complexes indexed by `ℤ`. -/
lemma rightDerivedFunctorHomologyIso_hom_app (n : ℕ) (X : C) :
    (F.rightDerivedFunctorHomologyIso n).hom.app X =
      (homologyFunctor D n).map
        (F.rightDerivedFunctorIsoKInjectiveReplacement.hom.app ((singleFunctor C 0).obj X) ≫
          Qh.map ((F.mapHomotopyCategory _).map
            ((TauCeti.singleFunctorCompKInjectiveReplacementIso C).hom.app X))) ≫
      (homologyFunctorFactorsh D n).hom.app _ ≫
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).map
        ((F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat).hom.app
          ((injectiveResolutions C).obj X)) ≫
      (ComplexShape.embeddingUpNat.extendHomotopyFunctorCompHomologyFunctorIso D
        (j := n) (j' := n) rfl).hom.app
          ((F.mapHomotopyCategory _).obj ((injectiveResolutions C).obj X)) := by
  dsimp only [rightDerivedFunctorHomologyIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom]
  simp only [Functor.map_comp, Category.assoc]
  -- The remaining components of the whiskered isomorphisms are equal to those of the statement
  -- by definition of whiskering and of `Functor.comp`.
  rfl

/-- The comparison `F(X)[0] ⟶ RF(X[0])`, followed by `RF` applied to the quasi-isomorphism
`X[0] ⟶ I` into the injective resolution of `X`, is `F` applied to that quasi-isomorphism followed
by the comparison `F(I) ⟶ RF(I)`. -/
private lemma rightDerivedFunctorSingleUnit_app_comp_map_ι' (X : C) :
    (F.rightDerivedFunctorSingleUnit 0).app X ≫
      F.rightDerivedFunctor.map ((singleFunctorIsoCompQ C 0).hom.app X ≫
        (quotientCompQhIso C).inv.app _ ≫
        Qh.map ((HomotopyCategory.quotient C _).map (injectiveResolution X).ι')) =
    (singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫ (quotientCompQhIso D).inv.app _ ≫
      Qh.map ((HomotopyCategory.quotient D _).map
        ((F.mapCochainComplexSingleFunctor 0).inv.app X ≫
          (F.mapHomologicalComplex _).map (injectiveResolution X).ι')) ≫
      F.rightDerivedFunctorUnith.app
        ((HomotopyCategory.quotient C _).obj (injectiveResolution X).cochainComplex) := by
  have h := F.rightDerivedFunctorUnith.naturality
    ((HomotopyCategory.quotient C _).map (injectiveResolution X).ι')
  simp only [Functor.comp_map] at h
  rw [rightDerivedFunctorSingleUnit_app]
  simp only [Category.assoc]
  rw [← F.rightDerivedFunctor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  rw [← h, Functor.map_comp, Functor.map_comp, Category.assoc]
  -- `F.mapHomotopyCategory` acts on the class of a morphism of complexes by applying `F`
  -- termwise, by definition.
  rfl

omit [HasInjectiveResolutions C] [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
  [HasDerivedCategory.{w'} D] in
/-- On the injective resolution `I` of `X`, the map `F(X) ⟶ H⁰(F(X[0])) ⟶ H⁰(F(I))` induced by the
quasi-isomorphism `X[0] ⟶ I`, read in the complex `F(I)` indexed by `ℕ`, is the canonical map
`F(X) ⟶ R⁰F(X)` computed from `I`. -/
@[reassoc]
private lemma singleObjHomologySelfIso_inv_homologyMap_extendHomologyIso_hom {X : C}
    (I : InjectiveResolution X) :
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj X)).inv ≫
      HomologicalComplex.homologyMap (((F.mapCochainComplexSingleFunctor 0).inv.app X ≫
        (F.mapHomologicalComplex _).map I.ι') ≫
        (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom) 0 ≫
      (((F.mapHomologicalComplex _).obj I.cocomplex).extendHomologyIso
        ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom =
    I.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ _).hom := by
  have key : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ I.ι'.f 0 ≫
      (I.cochainComplexXIso 0 0 rfl).hom = I.ι.f 0 := by
    rw [I.ι'_f_zero]
    simp
  -- Both sides factor through the projection from the cycles in degree `0` onto homology, and
  -- the cycles are a subobject of the term in degree `0`.
  rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_hom]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono (HomologicalComplex.iCycles _ 0)]
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i_assoc,
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
    HomologicalComplex.extendCyclesIso_hom_iCycles,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles]
  -- `I.cochainComplex` is by definition the extension of `I.cocomplex` along
  -- `ComplexShape.embeddingUpNat`; the rewrites below need `erw` to identify the two.
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    mapHomologicalComplex_map_f, mapHomologicalComplexExtendObjIso_hom_f]
  erw [F.mapHomologicalComplexExtendXIso_hom ComplexShape.embeddingUpNat (K := I.cocomplex)
    (i := 0) (i' := 0) rfl]
  -- Restate the goal through `I.cochainComplexXIso`, which is by definition the identification
  -- `HomologicalComplex.extendXIso` of the extension of `I.cocomplex` produced by the rewrite;
  -- in this form the source of the isomorphism is the degree-`0` term of `I.cochainComplex`.
  change _ ≫ ((((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj X)).hom ≫
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv) ≫
      F.map (I.ι'.f 0)) ≫ F.map (I.cochainComplexXIso 0 0 rfl).hom ≫ _) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    ← F.map_comp, key]

/-- Through the identification of the K-injective replacement of `X[0]` with the injective
resolution `I` of `X`, the map induced on `H⁰` by the comparison `F(X)[0] ⟶ RF(X[0])` is induced
by `F` applied to the quasi-isomorphism `X[0] ⟶ I`. -/
private lemma homologyFunctor_map_rightDerivedFunctorSingleUnit_app_comp (X : C) :
    (homologyFunctor D 0).map ((F.rightDerivedFunctorSingleUnit 0).app X) ≫
      (homologyFunctor D 0).map
        (F.rightDerivedFunctorIsoKInjectiveReplacement.hom.app ((singleFunctor C 0).obj X) ≫
          Qh.map ((F.mapHomotopyCategory _).map
            ((TauCeti.singleFunctorCompKInjectiveReplacementIso C).hom.app X))) =
      (homologyFunctor D 0).map ((singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫
        (quotientCompQhIso D).inv.app _ ≫ Qh.map ((HomotopyCategory.quotient D _).map
          ((F.mapCochainComplexSingleFunctor 0).inv.app X ≫
            (F.mapHomologicalComplex _).map (injectiveResolution X).ι'))) := by
  let I := injectiveResolution X
  let E := (HomotopyCategory.quotient C (.up ℤ)).obj I.cochainComplex
  have : IsIso ((TauCeti.kInjectiveReplacementAdjunction C).unit.app E) :=
    inferInstanceAs (IsIso ((whiskerLeft
      (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C)
      (TauCeti.kInjectiveReplacementAdjunction C).unit).app X))
  -- The identification of the K-injective replacement of `X[0]` with `I` is the replacement of
  -- the quasi-isomorphism `X[0] ⟶ I`, followed by the inverse of the unit at the K-injective `I`.
  have hσ : (TauCeti.singleFunctorCompKInjectiveReplacementIso C).hom.app X =
      (TauCeti.kInjectiveReplacement C).map ((singleFunctorIsoCompQ C 0).hom.app X ≫
        (quotientCompQhIso C).inv.app _ ≫ Qh.map ((HomotopyCategory.quotient C _).map I.ι')) ≫
      CategoryTheory.inv ((TauCeti.kInjectiveReplacementAdjunction C).unit.app E) := by
    simp only [TauCeti.singleFunctorCompKInjectiveReplacementIso, Iso.trans_hom, Iso.symm_hom,
      asIso_inv, NatTrans.comp_app, isoWhiskerRight_hom, whiskerRight_app, isoWhiskerLeft_hom,
      whiskerLeft_app, asIso_hom, TauCeti.singleToInjectiveResolutions_app, Functor.map_comp,
      Category.assoc, NatIso.isIso_inv_app]
    -- `Functor.comp` and the whiskered transformations evaluate by definition.
    rfl
  have hM : (F.rightDerivedFunctorSingleUnit 0).app X ≫
      F.rightDerivedFunctor.map ((singleFunctorIsoCompQ C 0).hom.app X ≫
        (quotientCompQhIso C).inv.app _ ≫ Qh.map ((HomotopyCategory.quotient C _).map I.ι')) ≫
      F.rightDerivedFunctorIsoKInjectiveReplacement.hom.app (Qh.obj E) ≫
      Qh.map ((F.mapHomotopyCategory _).map (CategoryTheory.inv
        ((TauCeti.kInjectiveReplacementAdjunction C).unit.app E))) =
    (singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫ (quotientCompQhIso D).inv.app _ ≫
      Qh.map ((HomotopyCategory.quotient D _).map
        ((F.mapCochainComplexSingleFunctor 0).inv.app X ≫
          (F.mapHomologicalComplex _).map I.ι')) := by
    have hu : (F.mapHomotopyCategory (ComplexShape.up ℤ)).map
        ((TauCeti.kInjectiveReplacementAdjunction C).unit.app E) ≫
        (F.mapHomotopyCategory (ComplexShape.up ℤ)).map (CategoryTheory.inv
          ((TauCeti.kInjectiveReplacementAdjunction C).unit.app E)) = 𝟙 _ := by
      rw [← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id]
    rw [reassoc_of% (F.rightDerivedFunctorSingleUnit_app_comp_map_ι' X),
      rightDerivedFunctorUnith_app]
    -- The objects `(F.mapHomotopyCategory _).obj ((HomotopyCategory.quotient _ _).obj K)` and
    -- `(HomotopyCategory.quotient _ _).obj ((F.mapHomologicalComplex _).obj K)` agree by
    -- definition of `F.mapHomotopyCategory`, which `erw` sees through.
    erw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Qh.map_comp, hu, Functor.map_id,
      Category.comp_id]
  have h := F.rightDerivedFunctorIsoKInjectiveReplacement.hom.naturality
    ((singleFunctorIsoCompQ C 0).hom.app X ≫ (quotientCompQhIso C).inv.app _ ≫
      Qh.map ((HomotopyCategory.quotient C _).map I.ι'))
  simp only [Functor.comp_map] at h
  rw [hσ]
  refine ((homologyFunctor D 0).map_comp _ _).symm.trans (congrArg _ ?_)
  rw [← hM, reassoc_of% h]
  -- `erw` is needed to see `HomotopyCategory` morphisms through its quotient category structure.
  erw [(F.mapHomotopyCategory _).map_comp, Qh.map_comp]
  -- The two sides differ only in how the intermediate objects of the homotopy category are
  -- written (through `Functor.comp`), and agree by definition.
  rfl

/-- Mathlib's canonical map `F(X) ⟶ R⁰F(X)` (`CategoryTheory.Functor.toRightDerivedZero`) is the
map induced on `H⁰` by the comparison `F(X)[0] ⟶ RF(X[0])`, read through the identifications
`H⁰(F(X)[0]) ≅ F(X)` and `H⁰(RF(X[0])) ≅ R⁰F(X)` (`rightDerivedFunctorHomologyIso`). -/
theorem toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit (X : C) :
    F.toRightDerivedZero.app X =
      (singleFunctorCompHomologyFunctorIso D 0).inv.app (F.obj X) ≫
        (homologyFunctor D 0).map ((F.rightDerivedFunctorSingleUnit 0).app X) ≫
        (F.rightDerivedFunctorHomologyIso 0).hom.app X := by
  symm
  let I := injectiveResolution X
  let ψ := (F.mapCochainComplexSingleFunctor 0).inv.app X ≫ (F.mapHomologicalComplex _).map I.ι'
  -- Step 1 is `homologyFunctor_map_rightDerivedFunctorSingleUnit_app_comp`.
  -- Step 2: cohomology in the derived category of `F(X)[0] ⟶ F(I)` is the map induced on the
  -- homology of complexes.
  have h₂ {Z : D} (rest : (HomotopyCategory.homologyFunctor D _ 0).obj
      ((HomotopyCategory.quotient D _).obj ((F.mapHomologicalComplex _).obj I.cochainComplex)) ⟶
        Z) :
      (singleFunctorCompHomologyFunctorIso D 0).inv.app (F.obj X) ≫
        (homologyFunctor D 0).map ((singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫
          (quotientCompQhIso D).inv.app _ ≫ Qh.map ((HomotopyCategory.quotient D _).map ψ)) ≫
        ((homologyFunctor D 0).map ((quotientCompQhIso D).hom.app _) ≫
          (homologyFunctorFactors D 0).hom.app _ ≫
          (HomotopyCategory.homologyFunctorFactors D _ 0).inv.app _) ≫ rest =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj X)).inv ≫
        HomologicalComplex.homologyMap ψ 0 ≫
        (HomotopyCategory.homologyFunctorFactors D _ 0).inv.app _ ≫ rest := by
    have h := (quotientCompQhIso D).hom.naturality ψ
    simp only [Functor.comp_map] at h
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Category.assoc, Category.assoc, h]
    -- The two objects at which `quotientCompQhIso D` is evaluated are both `F(X)[0]`, written
    -- `(CochainComplex.singleFunctor D 0).obj (F.obj X)` and `(F ⋙ CochainComplex.singleFunctor D
    -- 0).obj X`; `erw` identifies them.
    erw [Iso.inv_hom_id_app_assoc]
    rw [Functor.map_comp, Category.assoc, homologyFunctorFactors_hom_naturality_assoc]
    simp [singleFunctorCompHomologyFunctorIso, singleFunctorIsoCompQ]
  -- Step 3: the homology of the extension of `F(I)` from `ℕ` to `ℤ` is that of `F(I)`.
  have h₃ {K L : CochainComplex D ℤ} (g : K ⟶ L) :
      (HomotopyCategory.homologyFunctorFactors D _ 0).inv.app K ≫
        (HomotopyCategory.homologyFunctor D _ 0).map ((HomotopyCategory.quotient D _).map g) ≫
        (HomotopyCategory.homologyFunctorFactors D _ 0).hom.app L =
      HomologicalComplex.homologyMap g 0 := by
    have h := (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.naturality g
    simp only [Functor.comp_map] at h
    rw [h, Iso.inv_hom_id_app_assoc, HomologicalComplex.homologyFunctor_map]
  -- This is the definition of `Functor.toRightDerivedZero`, computed with the chosen injective
  -- resolution of `X`.
  have hD : F.toRightDerivedZero.app X = I.toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀ _).hom ≫
      (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) 0).inv.app _ := rfl
  rw [rightDerivedFunctorHomologyIso_hom_app]
  -- The remaining identifications are stated on `I.cochainComplex`, the extension of
  -- `I.cocomplex`; `erw` identifies the objects of the homotopy category involved.
  erw [reassoc_of% (F.homologyFunctor_map_rightDerivedFunctorSingleUnit_app_comp X),
    homologyFunctorFactorsh_hom_app_quotient_obj D
    ((F.mapHomologicalComplex _).obj I.cochainComplex),
    mapHomotopyCategoryExtendIso_hom_app_quotient_obj,
    ComplexShape.Embedding.extendHomotopyFunctorCompHomologyFunctorIso_hom_app_quotient_obj]
  rw [hD, ← F.singleObjHomologySelfIso_inv_homologyMap_extendHomologyIso_hom_assoc I]
  erw [h₂, reassoc_of% (h₃ _), ← HomologicalComplex.homologyMap_comp_assoc]
  -- Both sides now agree up to the identification of `(injectiveResolutions C).obj X` with the
  -- class of `I.cocomplex`, which holds by definition.
  rfl

end CategoryTheory.Functor
