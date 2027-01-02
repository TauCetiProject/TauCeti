/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Map
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor
public import TauCeti.CategoryTheory.Abelian.Injective.Extend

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

For a left exact functor, the degree-zero comparison is invertible. The natural comparisons
also identify degree-zero cohomology with the ordinary composite when an exact functor is
applied before or after the total right derived functor. For an exact functor `F` the cohomology
of `RF(L)` is `F(Hⁿ(L))` in every degree `n`, for every complex `L`
(`CategoryTheory.Functor.rightDerivedFunctorCompHomologyFunctorIso`).

## References

* [Stacks Project, Lemma 13.31.7 (Tag 070K)](https://stacks.math.columbia.edu/tag/070K): a right
  derived functor computed by K-injective complexes takes the value `F(I)` on a K-injective `I`.
-/

public section

noncomputable section

open CategoryTheory Category DerivedCategory Functor

universe w w' w'' v v' u u'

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

variable (C) in
/-- In the derived category, an object `X` placed in degree `0` is identified with its injective
resolution, extended by zero to a complex indexed by `ℤ`, naturally in `X`, through the
quasi-isomorphism `X[0] ⟶ I`. -/
def singleFunctorIsoInjectiveResolutionsCompQh :
    singleFunctor C 0 ≅
      (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C) ⋙ Qh :=
  singleFunctorIsoCompQ C 0 ≪≫ isoWhiskerLeft _ (quotientCompQhIso C).symm ≪≫
    asIso (whiskerRight singleToInjectiveResolutions Qh)

lemma singleFunctorIsoInjectiveResolutionsCompQh_hom_app (X : C) :
    (singleFunctorIsoInjectiveResolutionsCompQh C).hom.app X =
      (singleFunctorIsoCompQ C 0).hom.app X ≫ (quotientCompQhIso C).inv.app _ ≫
        Qh.map ((HomotopyCategory.quotient C _).map (injectiveResolution X).ι') :=
  (rfl)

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
  isoWhiskerRight (singleFunctorIsoInjectiveResolutionsCompQh C) _ ≪≫
    (asIso (whiskerLeft _ (kInjectiveReplacementAdjunction C).unit)).symm

end TauCeti

namespace CategoryTheory.Functor

section

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The cohomology in the derived category of `F` applied to the injective resolution of `X`,
extended by zero to a complex indexed by `ℤ`, is the classical right derived functor `RⁿF(X)`,
naturally in `X`. -/
def extendInjectiveResolutionsHomologyIso (n : ℕ) :
    injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C ⋙
      F.mapHomotopyCategory _ ⋙ Qh ⋙ homologyFunctor D n ≅ F.rightDerived n :=
  isoWhiskerLeft (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C ⋙
      F.mapHomotopyCategory _) (homologyFunctorFactorsh D n) ≪≫
    isoWhiskerLeft (injectiveResolutions C)
      (isoWhiskerRight (F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat)
          (HomotopyCategory.homologyFunctor D _ n) ≪≫
        isoWhiskerLeft (F.mapHomotopyCategory _)
          (ComplexShape.embeddingUpNat.extendHomotopyFunctorCompHomologyFunctorIso D (j := n) rfl))

/-- The identification of `Hⁿ(F(I))` with `RⁿF(X)` is the composite of the comparisons of
cohomology in the derived category, in the homotopy category and along the extension of complexes
indexed by `ℕ` to complexes indexed by `ℤ`. -/
lemma extendInjectiveResolutionsHomologyIso_hom_app (n : ℕ) (X : C) :
    (F.extendInjectiveResolutionsHomologyIso n).hom.app X =
      (homologyFunctorFactorsh D n).hom.app _ ≫
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).map
        ((F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat).hom.app
          ((injectiveResolutions C).obj X)) ≫
      (ComplexShape.embeddingUpNat.extendHomotopyFunctorCompHomologyFunctorIso D
        (j := n) (j' := n) rfl).hom.app
          ((F.mapHomotopyCategory _).obj ((injectiveResolutions C).obj X)) :=
  (rfl)

/-- The identification of `Hⁿ(F(I))` with `RⁿF(X)` is natural in the functor `F`. -/
lemma extendInjectiveResolutionsHomologyIso_hom_app_naturality_functor {F G : C ⥤ D} [F.Additive]
    [G.Additive] (τ : F ⟶ G) (n : ℕ) (X : C) :
    (homologyFunctor D n).map (Qh.map ((NatTrans.mapHomotopyCategory τ _).app
        ((ComplexShape.embeddingUpNat.extendHomotopyFunctor C).obj
          ((injectiveResolutions C).obj X)))) ≫
        (G.extendInjectiveResolutionsHomologyIso n).hom.app X =
      (F.extendInjectiveResolutionsHomologyIso n).hom.app X ≫
        (NatTrans.rightDerived τ n).app X := by
  let e := ComplexShape.embeddingUpNat
  let I := (injectiveResolutions C).obj X
  have h₁ := (homologyFunctorFactorsh D n).hom.naturality
    ((NatTrans.mapHomotopyCategory τ _).app ((e.extendHomotopyFunctor C).obj I))
  have h₂ := (HomotopyCategory.homologyFunctor D (.up ℤ) n).congr_map
    (mapHomotopyCategoryExtendIso_hom_app_naturality_functor e τ I)
  have h₃ := (e.extendHomotopyFunctorCompHomologyFunctorIso D (j := n) (j' := n) rfl).hom.naturality
    ((NatTrans.mapHomotopyCategory τ _).app I)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  rw [extendInjectiveResolutionsHomologyIso_hom_app, extendInjectiveResolutionsHomologyIso_hom_app]
  -- paste the naturality squares of the three comparisons; the last vertical map is
  -- `NatTrans.rightDerived τ n` by definition
  exact ((CommSq.mk h₁.symm).horiz_comp ((CommSq.mk h₂.symm).horiz_comp (CommSq.mk h₃.symm))).w.symm

/-- For an additive functor between abelian categories with injective resolutions in the
source, the comparison on the image of the extended chosen resolution identifies cohomology
with classical derived functors via extension by zero and the homotopy quotient. -/
lemma map_quotientCompQhIso_inv_app_comp_extendInjectiveResolutionsHomologyIso_hom_app
    (A : C) (n : ℕ) :
    (homologyFunctor D n).map ((quotientCompQhIso D).inv.app
        ((F.mapHomologicalComplex _).obj (injectiveResolution A).cochainComplex)) ≫
      (F.extendInjectiveResolutionsHomologyIso n).hom.app A =
    (homologyFunctorFactors D n).hom.app
      ((F.mapHomologicalComplex _).obj (injectiveResolution A).cochainComplex) ≫
    (HomologicalComplex.mapExtendHomologyIso F (injectiveResolution A).cocomplex
      ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫
    (HomotopyCategory.homologyFunctorFactors D (.up ℕ) n).inv.app
      ((F.mapHomologicalComplex _).obj (injectiveResolution A).cocomplex) := by
  let I := injectiveResolution A
  let K := (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  let K' := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e := ComplexShape.embeddingUpNat
  -- `K` is the termwise image of `I.cochainComplex`, which is `I.cocomplex.extend e` by definition.
  let φ : K ⟶ K'.extend e := (HomologicalComplex.mapExtendIso F I.cocomplex e).hom
  have h : (F.extendInjectiveResolutionsHomologyIso n).hom.app A =
      ((homologyFunctor D n).map ((quotientCompQhIso D).hom.app K) ≫
        (homologyFunctorFactors D n).hom.app K ≫
        (HomotopyCategory.homologyFunctorFactors D (.up ℤ) n).inv.app K) ≫
      (HomotopyCategory.quotient D (.up ℤ) ⋙ HomotopyCategory.homologyFunctor D (.up ℤ) n).map φ ≫
      (HomotopyCategory.homologyFunctorFactors D (.up ℤ) n).hom.app (K'.extend e) ≫
        (K'.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).hom ≫
        (HomotopyCategory.homologyFunctorFactors D (.up ℕ) n).inv.app K' := by
    rw [extendInjectiveResolutionsHomologyIso_hom_app]
    -- The chosen resolution in the homotopy category is the quotient of `I.cocomplex`, so each
    -- of the three comparisons is evaluated at a quotient object.
    exact congrArg₂ (· ≫ ·) (homologyFunctorFactorsh_hom_app_quotient_obj D K n)
      (congrArg₂ (· ≫ ·) (congrArg (HomotopyCategory.homologyFunctor D (.up ℤ) n).map
        (F.mapHomotopyCategoryExtendIso_hom_app_quotient_obj e I.cocomplex))
        (e.extendHomotopyFunctorCompHomologyFunctorIso_hom_app_quotient_obj D rfl K'))
  rw [h, HomologicalComplex.mapExtendHomologyIso_hom]
  -- Use the abbreviation `K` for the termwise image of `I.cochainComplex`.
  change (homologyFunctor D n).map ((quotientCompQhIso D).inv.app K) ≫ _ =
    (homologyFunctorFactors D n).hom.app K ≫ _
  have hq : (homologyFunctor D n).map ((quotientCompQhIso D).inv.app K) ≫
      (homologyFunctor D n).map ((quotientCompQhIso D).hom.app K) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id]
  simp only [Category.assoc]
  -- `(F.rightDerived n).obj A` is by definition the homology of the quotient of `K'`.
  refine ((reassoc_of% hq) _).trans ?_
  rw [NatIso.naturality_1_assoc, HomologicalComplex.homologyFunctor_map]
  -- As at `φ`, `I.cochainComplex` is `I.cocomplex.extend e` by definition.
  exact congrArg ((homologyFunctorFactors D n).hom.app K ≫ ·) (Category.assoc _ _ _).symm

end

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
    F.extendInjectiveResolutionsHomologyIso n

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
  simp only [Functor.map_comp, Category.assoc, extendInjectiveResolutionsHomologyIso_hom_app]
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
  simp only [mapHomotopyCategory_map]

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
      asIso_inv, NatTrans.comp_app, isoWhiskerRight_hom, whiskerRight_app,
      TauCeti.singleFunctorIsoInjectiveResolutionsCompQh_hom_app, NatIso.isIso_inv_app]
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
    dsimp only [E, I, Functor.comp_obj, Functor.id_obj,
      mapHomotopyCategory_obj_quotient_obj] at hu ⊢
    rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Qh.map_comp, hu, Functor.map_id,
      Category.comp_id]
  have h := F.rightDerivedFunctorIsoKInjectiveReplacement.hom.naturality
    ((singleFunctorIsoCompQ C 0).hom.app X ≫ (quotientCompQhIso C).inv.app _ ≫
      Qh.map ((HomotopyCategory.quotient C _).map I.ι'))
  simp only [Functor.comp_map] at h
  rw [hσ]
  refine ((homologyFunctor D 0).map_comp _ _).symm.trans (congrArg _ ?_)
  rw [← hM, reassoc_of% h]
  dsimp only [E, I, Functor.comp_obj, Functor.id_obj, mapHomotopyCategory_obj_quotient_obj]
  -- Composition in the homotopy quotient requires semireducible transparency to apply
  -- `Functor.map_comp`; the object identification above uses its explicit computation lemma.
  erw [(F.mapHomotopyCategory _).map_comp, Qh.map_comp]
  -- `injectiveResolutions` and `ComplexShape.Embedding.extendHomotopyFunctor` identify the
  -- remaining intermediate object with the class of `I.cochainComplex`.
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

/-- For a left exact functor, the comparison from `F(X)[0]` to the total right derived
functor on `X[0]` is an isomorphism on degree-zero cohomology. -/
instance isIso_homologyFunctor_map_rightDerivedFunctorSingleUnit_app
    [CategoryTheory.Limits.PreservesFiniteLimits F] (X : C) :
    IsIso ((homologyFunctor D 0).map ((F.rightDerivedFunctorSingleUnit 0).app X)) := by
  rw [← isIso_comp_left_iff ((singleFunctorCompHomologyFunctorIso D 0).inv.app (F.obj X)),
    ← isIso_comp_right_iff _ ((F.rightDerivedFunctorHomologyIso 0).hom.app X), Category.assoc,
    ← F.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit X]
  infer_instance

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open Limits

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} E]

/-- After an exact functor, the degree-zero cohomology of a total right derived functor on
a single object identifies naturally with the composite of the ordinary functors. -/
def rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso
    (R : A ⥤ B) (G : B ⥤ E) [R.Additive] [PreservesFiniteLimits R]
    [HasInjectiveResolutions A] [TauCeti.HasKInjectiveResolutions A]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    R ⋙ G ≅ singleFunctor A 0 ⋙ R.rightDerivedFunctor ⋙
      G.mapDerivedCategory ⋙ homologyFunctor E 0 := by
  let t := whiskerRight (R.rightDerivedFunctorSingleUnit 0)
    (G.mapDerivedCategory ⋙ homologyFunctor E 0)
  have (X : A) : IsIso (t.app X) :=
    (NatIso.isIso_map_iff (G.mapDerivedCategoryCompHomologyFunctorIso 0)
      ((R.rightDerivedFunctorSingleUnit 0).app X)).mpr (by
        dsimp only [Functor.comp_map]
        infer_instance)
  have := NatIso.isIso_of_isIso_app t
  exact isoWhiskerLeft (R ⋙ G) (singleFunctorCompHomologyFunctorIso E 0).symm ≪≫
    isoWhiskerLeft R (isoWhiskerRight (G.mapDerivedCategorySingleFunctor 0).symm
      (homologyFunctor E 0)) ≪≫ asIso t

/-- The degree-zero comparison for an exact functor after a total right derived functor
uses the exact functor's single-complex comparison followed by the right derived unit. -/
@[reassoc]
theorem rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso_hom_app
    (R : A ⥤ B) (G : B ⥤ E) [R.Additive] [PreservesFiniteLimits R]
    [HasInjectiveResolutions A] [TauCeti.HasKInjectiveResolutions A]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (X : A) :
    (R.rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso G).hom.app X =
      (singleFunctorCompHomologyFunctorIso E 0).inv.app (G.obj (R.obj X)) ≫
        (homologyFunctor E 0).map ((G.mapDerivedCategorySingleFunctor 0).inv.app (R.obj X)) ≫
        (homologyFunctor E 0).map (G.mapDerivedCategory.map
          ((R.rightDerivedFunctorSingleUnit 0).app X)) := by
  simp [rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso]

/-- Before a total right derived functor, the image of a single object under an exact functor
can be replaced by the single complex of its ordinary image, and degree-zero cohomology
then recovers the ordinary composite naturally. -/
def mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso
    (H : A ⥤ B) (R : B ⥤ E) [R.Additive] [PreservesFiniteLimits R]
    [HasInjectiveResolutions B] [TauCeti.HasKInjectiveResolutions B]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    H ⋙ R ≅ singleFunctor A 0 ⋙ H.mapDerivedCategory ⋙
      R.rightDerivedFunctor ⋙ homologyFunctor E 0 := by
  let t := whiskerRight (R.rightDerivedFunctorSingleUnit 0) (homologyFunctor E 0)
  have (X : B) : IsIso (t.app X) :=
    inferInstanceAs (IsIso ((homologyFunctor E 0).map ((R.rightDerivedFunctorSingleUnit 0).app X)))
  have := NatIso.isIso_of_isIso_app t
  exact isoWhiskerLeft (H ⋙ R) (singleFunctorCompHomologyFunctorIso E 0).symm ≪≫
    isoWhiskerLeft H (asIso t) ≪≫
    isoWhiskerRight (H.mapDerivedCategorySingleFunctor 0).symm
      (R.rightDerivedFunctor ⋙ homologyFunctor E 0)

/-- The degree-zero comparison for a total right derived functor after an exact functor
uses the right derived unit followed by the exact functor's single-complex comparison. -/
@[reassoc]
theorem mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso_hom_app
    (H : A ⥤ B) (R : B ⥤ E) [R.Additive] [PreservesFiniteLimits R]
    [HasInjectiveResolutions B] [TauCeti.HasKInjectiveResolutions B]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (X : A) :
    (H.mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso R).hom.app X =
      (singleFunctorCompHomologyFunctorIso E 0).inv.app (R.obj (H.obj X)) ≫
        (homologyFunctor E 0).map ((R.rightDerivedFunctorSingleUnit 0).app (H.obj X)) ≫
        (homologyFunctor E 0).map (R.rightDerivedFunctor.map
          ((H.mapDerivedCategorySingleFunctor 0).inv.app X)) := by
  simp [mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso]

/-- For an exact functor `F`, the cohomology of `RF(L)` is `F` applied to the cohomology of `L`,
naturally in `L`. -/
def rightDerivedFunctorCompHomologyFunctorIso (F : A ⥤ B) [F.Additive]
    [TauCeti.HasKInjectiveResolutions A] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) : F.rightDerivedFunctor ⋙ homologyFunctor B n ≅ homologyFunctor A n ⋙ F :=
  isoWhiskerRight F.rightDerivedFunctorIsoMapDerivedCategory (homologyFunctor B n) ≪≫
    F.mapDerivedCategoryCompHomologyFunctorIso n

/-- The comparison `Hⁿ(RF(L)) ≅ F(Hⁿ(L))` for an exact functor `F` is induced by the comparison of
`RF` with the functor that `F` induces on derived categories. -/
@[reassoc]
theorem rightDerivedFunctorCompHomologyFunctorIso_hom_app (F : A ⥤ B) [F.Additive]
    [TauCeti.HasKInjectiveResolutions A] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) (L : DerivedCategory A) :
    (F.rightDerivedFunctorCompHomologyFunctorIso n).hom.app L =
      (homologyFunctor B n).map (F.rightDerivedFunctorIsoMapDerivedCategory.hom.app L) ≫
        (F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app L := by
  simp [rightDerivedFunctorCompHomologyFunctorIso]

end CategoryTheory.Functor
