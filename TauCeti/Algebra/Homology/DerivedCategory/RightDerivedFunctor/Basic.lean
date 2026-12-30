/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.CategoryTheory.Functor.Derived.RightDerived.Basic

/-!
# Unbounded right derived functors

Let `F : C ⥤ D` be an additive functor between abelian categories, where every cochain complex
in `C`, with no boundedness assumption, has a K-injective replacement
(`TauCeti.HasKInjectiveResolutions C`, which holds for Grothendieck abelian categories, such as
sheaves of modules). The right derived functor
`F.rightDerivedFunctor : DerivedCategory C ⥤ DerivedCategory D` applies `F` termwise to a
K-injective replacement: it is the composite of the K-injective replacement functor
`TauCeti.kInjectiveReplacement C`, the functor `F.mapHomotopyCategory` induced on homotopy
categories, and the localization functor `DerivedCategory.Qh`
(`CategoryTheory.Functor.rightDerivedFunctorIsoKInjectiveReplacement`).

Together with the transformation `F.rightDerivedFunctorUnith` induced by the replacement maps
`K ⟶ I(K)`, it is a right derived functor of `F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh`
with respect to the quasi-isomorphisms, in the sense of Mathlib's
`CategoryTheory.Functor.IsRightDerivedFunctor`: a left Kan extension along `DerivedCategory.Qh`.
It is an absolute right derived functor: for every functor `G`, `RF ⋙ G` is a right derived
functor of `F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⋙ G`
(`CategoryTheory.Functor.isRightDerivedFunctor_rightDerivedFunctor_comp`). It is triangulated,
and its value on a K-injective complex `I` is `F(I)`
(`CategoryTheory.Functor.rightDerivedFunctorObjIso`), naturally in `I`
(`CategoryTheory.Functor.rightDerivedFunctorObjIso_hom_naturality`). An exact functor is its own
right derived functor: `F.rightDerivedFunctor ≅ F.mapDerivedCategory`
(`CategoryTheory.Functor.rightDerivedFunctorIsoMapDerivedCategory`); in particular the right derived
functor of the identity is the identity (`CategoryTheory.Functor.rightDerivedFunctorIdIso`).
Isomorphic functors have isomorphic right derived functors
(`CategoryTheory.NatIso.rightDerivedFunctor`). The transformation `F.rightDerivedFunctorUnith`
is invertible on a complex `P` when `F` sends the quasi-isomorphisms from `P` to K-injective
complexes to quasi-isomorphisms
(`CategoryTheory.Functor.isIso_rightDerivedFunctorUnith_app_of_quasiIso_map`). It
commutes with the shifts, and on single complexes it gives the comparison
`F(X)[n] ⟶ RF(X[n])` (`CategoryTheory.Functor.rightDerivedFunctorSingleUnit`).

Mathlib's `CategoryTheory.Functor.rightDerivedFunctorPlus` is the analogous construction on
bounded below derived categories, using injective resolutions.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Lemma 13.31.7 (Tag 070K)](https://stacks.math.columbia.edu/tag/070K).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Limits TauCeti Functor

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasKInjectiveResolutions C]
  (F : C ⥤ D) [F.Additive]

/-- The right derived functor `RF : D(C) ⥤ D(D)` of an additive functor `F : C ⥤ D`, computed
by applying `F` termwise to K-injective replacements. -/
def rightDerivedFunctor : DerivedCategory C ⥤ DerivedCategory D :=
  kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh

/-- The right derived functor `RF` is the composite of the K-injective replacement functor, the
functor induced by `F` on homotopy categories, and the localization functor `DerivedCategory.Qh`.
-/
def rightDerivedFunctorIsoKInjectiveReplacement :
    F.rightDerivedFunctor ≅ kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  Iso.refl _

/-- The natural transformation `F(K) ⟶ RF(K)` induced by the K-injective replacements
`K ⟶ I(K)`. -/
def rightDerivedFunctorUnith :
    F.mapHomotopyCategory (.up ℤ) ⋙ Qh ⟶ Qh ⋙ F.rightDerivedFunctor :=
  (kInjectiveReplacementAdjunction C).whiskerRightUnit (F.mapHomotopyCategory (.up ℤ) ⋙ Qh)

lemma rightDerivedFunctorUnith_app (K : HomotopyCategory C (.up ℤ)) :
    F.rightDerivedFunctorUnith.app K =
      Qh.map ((F.mapHomotopyCategory _).map ((kInjectiveReplacementAdjunction C).unit.app K)) ≫
        F.rightDerivedFunctorIsoKInjectiveReplacement.inv.app (Qh.obj K) :=
  (Adjunction.whiskerRightUnit_app _ _ _).trans (Category.comp_id _).symm

/-- The identification of `RF L` with `F(I(L))`, read backwards, is the comparison
`F(I(L)) ⟶ RF(I(L))` followed by `RF` of the counit `I(L) ⟶ L`. -/
lemma rightDerivedFunctorIsoKInjectiveReplacement_inv_app (L : DerivedCategory C) :
    F.rightDerivedFunctorIsoKInjectiveReplacement.inv.app L =
      F.rightDerivedFunctorUnith.app ((kInjectiveReplacement C).obj L) ≫
        F.rightDerivedFunctor.map ((kInjectiveReplacementAdjunction C).counit.app L) := by
  rw [rightDerivedFunctorUnith_app, Category.assoc,
    ← F.rightDerivedFunctorIsoKInjectiveReplacement.inv.naturality, Functor.comp_map,
    Functor.comp_map, ← Qh.map_comp_assoc, ← Functor.map_comp,
    (kInjectiveReplacementAdjunction C).right_triangle_components]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.id_obj]

/-- Let `P` be a cochain complex such that `F` sends every quasi-isomorphism from `P` to a
K-injective complex to a quasi-isomorphism. Then the comparison `F(P) ⟶ RF(P)` is an isomorphism
at `P`. -/
lemma isIso_rightDerivedFunctorUnith_app_of_quasiIso_map {P : CochainComplex C ℤ}
    (hP : ∀ {I : CochainComplex C ℤ} [I.IsKInjective] (g : P ⟶ I) [QuasiIso g],
      QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map g)) :
    IsIso (F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj P)) := by
  rw [rightDerivedFunctorUnith_app]
  have : IsIso (Qh.map ((F.mapHomotopyCategory _).map
      ((kInjectiveReplacementAdjunction C).unit.app ((HomotopyCategory.quotient _ _).obj P)))) := by
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient _ _).map_surjective
      ((kInjectiveReplacementAdjunction C).unit.app ((HomotopyCategory.quotient _ _).obj P))
    have := quasiIso_of_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app g hg
    rw [isIso_Qh_map_iff, ← hg, Functor.mapHomotopyCategory_map,
      HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
    exact hP g
  infer_instance

instance : F.rightDerivedFunctor.IsRightDerivedFunctor F.rightDerivedFunctorUnith
    (HomotopyCategory.quasiIso C (.up ℤ)) :=
  (kInjectiveReplacementAdjunction C).isRightDerivedFunctor_whiskerRightUnit _ _

/-- The right derived functor is an absolute right derived functor: for every functor
`G : D(D) ⥤ H`, the composite `RF ⋙ G` is a right derived functor of
`F.mapHomotopyCategory (.up ℤ) ⋙ Qh ⋙ G` with respect to the quasi-isomorphisms, with the
transformation induced by `F.rightDerivedFunctorUnith`. Natural transformations out of `RF ⋙ G`
are therefore determined by their values on the images of all complexes. -/
instance isRightDerivedFunctor_rightDerivedFunctor_comp {H : Type*} [Category* H]
    (G : DerivedCategory D ⥤ H) :
    (F.rightDerivedFunctor ⋙ G).IsRightDerivedFunctor
      (whiskerRight F.rightDerivedFunctorUnith G ≫ (associator _ _ _).hom)
      (HomotopyCategory.quasiIso C (.up ℤ)) := by
  have h := (kInjectiveReplacementAdjunction C).isRightDerivedFunctor_whiskerRightUnit
    ((F.mapHomotopyCategory (.up ℤ) ⋙ Qh) ⋙ G) (HomotopyCategory.quasiIso C (.up ℤ))
  have e : whiskerRight F.rightDerivedFunctorUnith G ≫ (associator _ _ _).hom =
      (kInjectiveReplacementAdjunction C).whiskerRightUnit _ := by
    ext K
    simp [rightDerivedFunctorUnith, rightDerivedFunctor]
  rw [e]
  exact h

noncomputable instance : F.rightDerivedFunctor.CommShift ℤ :=
  inferInstanceAs ((kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh).CommShift ℤ)

instance : F.rightDerivedFunctor.IsTriangulated :=
  inferInstanceAs (kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh).IsTriangulated

/-- The comparison `F(K) ⟶ RF(K)` commutes with the shifts. -/
instance : NatTrans.CommShift F.rightDerivedFunctorUnith ℤ := by
  let G := F.mapHomotopyCategory (.up ℤ) ⋙ Qh
  have e : (kInjectiveReplacementAdjunction C).whiskerRightUnit G = G.leftUnitor.inv ≫
      whiskerRight (kInjectiveReplacementAdjunction C).unit G ≫ (associator _ _ G).hom := by
    ext K
    simp
  -- Expose the whiskered unit while retaining the shift instance on the composite functor
  -- `G`; unfolding the goal also unfolds the derived functor and changes instance inference.
  change NatTrans.CommShift ((kInjectiveReplacementAdjunction C).whiskerRightUnit G) ℤ
  rw [e]
  infer_instance

/-- The comparison `F(X)[n] ⟶ RF(X[n])` for an object `X` placed in degree `n`: the value of
`F.rightDerivedFunctorUnith` on the single complex `X[n]`. -/
def rightDerivedFunctorSingleUnit (n : ℤ) :
    F ⋙ singleFunctor D n ⟶ singleFunctor C n ⋙ F.rightDerivedFunctor :=
  whiskerLeft F (singleFunctorIsoCompQ D n).hom ≫
    whiskerLeft (F ⋙ CochainComplex.singleFunctor D n) (quotientCompQhIso D).inv ≫
    whiskerRight (whiskerRight (F.mapCochainComplexSingleFunctor n).inv
      (HomotopyCategory.quotient D (.up ℤ))) Qh ≫
    whiskerLeft (CochainComplex.singleFunctor C n ⋙ HomotopyCategory.quotient C (.up ℤ))
      F.rightDerivedFunctorUnith ≫
    whiskerRight (whiskerLeft (CochainComplex.singleFunctor C n) (quotientCompQhIso C).hom ≫
      (singleFunctorIsoCompQ C n).inv) F.rightDerivedFunctor

/-- The comparison `F(X)[n] ⟶ RF(X[n])` is induced by the comparison `F(K) ⟶ RF(K)` on the single
complex `K = X[n]`, through `F(X[n]) ≅ F(X)[n]`. -/
lemma rightDerivedFunctorSingleUnit_app (n : ℤ) (X : C) :
    (F.rightDerivedFunctorSingleUnit n).app X =
      (singleFunctorIsoCompQ D n).hom.app (F.obj X) ≫ (quotientCompQhIso D).inv.app _ ≫
        Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
          ((F.mapCochainComplexSingleFunctor n).inv.app X)) ≫
        F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient C (.up ℤ)).obj
          ((CochainComplex.singleFunctor C n).obj X)) ≫
        F.rightDerivedFunctor.map ((quotientCompQhIso C).hom.app _ ≫
          (singleFunctorIsoCompQ C n).inv.app X) := by
  dsimp only [rightDerivedFunctorSingleUnit, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  simp only [Functor.comp_obj, Functor.map_comp]

/-- On a K-injective complex, the comparison `F(K) ⟶ RF(K)` is an isomorphism. -/
instance (K : HomotopyCategory C (.up ℤ)) [CochainComplex.IsKInjective K.as] :
    IsIso (F.rightDerivedFunctorUnith.app K) := by
  rw [rightDerivedFunctorUnith_app]
  infer_instance

/-- The right derived functor sends a K-injective complex `I` to `F(I)`. -/
def rightDerivedFunctorObjIso (I : CochainComplex C ℤ) [I.IsKInjective] :
    F.rightDerivedFunctor.obj (Q.obj I) ≅ Q.obj ((F.mapHomologicalComplex _).obj I) :=
  have : CochainComplex.IsKInjective ((HomotopyCategory.quotient _ _).obj I).as := ‹_›
  F.rightDerivedFunctor.mapIso ((quotientCompQhIso C).app I).symm ≪≫
    (asIso (F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj I))).symm ≪≫
    Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).app I) ≪≫ (quotientCompQhIso D).app _

/-- The isomorphisms `RF(I) ≅ F(I)` on K-injective complexes are natural: for a morphism
`φ : I ⟶ J` of K-injective complexes, `RF` acts on `Q.map φ` as `F` acts termwise on `φ`. -/
@[reassoc]
lemma rightDerivedFunctorObjIso_hom_naturality {I J : CochainComplex C ℤ} [I.IsKInjective]
    [J.IsKInjective] (φ : I ⟶ J) :
    F.rightDerivedFunctor.map (Q.map φ) ≫ (F.rightDerivedFunctorObjIso J).hom =
      (F.rightDerivedFunctorObjIso I).hom ≫ Q.map ((F.mapHomologicalComplex _).map φ) := by
  have : CochainComplex.IsKInjective ((HomotopyCategory.quotient _ _).obj I).as := ‹_›
  have : CochainComplex.IsKInjective ((HomotopyCategory.quotient _ _).obj J).as := ‹_›
  have h₁ := (quotientCompQhIso C).inv.naturality φ
  have h₂ := F.rightDerivedFunctorUnith.naturality ((HomotopyCategory.quotient _ _).map φ)
  have h₃ := Qh.congr_map ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.naturality φ)
  have h₄ := (quotientCompQhIso D).hom.naturality ((F.mapHomologicalComplex _).map φ)
  simp only [Functor.map_comp] at h₃
  dsimp at h₁ h₂ h₃ h₄
  have h₂' : F.rightDerivedFunctor.map (Qh.map ((HomotopyCategory.quotient _ _).map φ)) ≫
      CategoryTheory.inv (F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj J)) =
      CategoryTheory.inv (F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj I)) ≫
        Qh.map ((HomotopyCategory.quotient _ _).map ((F.mapHomologicalComplex _).map φ)) := by
    rw [IsIso.eq_inv_comp, ← reassoc_of% h₂, IsIso.hom_inv_id, Category.comp_id]
  simp only [rightDerivedFunctorObjIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv, asIso_inv, Category.assoc]
  rw [← F.rightDerivedFunctor.map_comp_assoc, h₁, F.rightDerivedFunctor.map_comp_assoc,
    reassoc_of% h₂', reassoc_of% h₃, h₄]

/-- An exact functor is its own right derived functor: `RF` is the functor `F.mapDerivedCategory`
induced by `F` on derived categories. -/
def rightDerivedFunctorIsoMapDerivedCategory [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    F.rightDerivedFunctor ≅ F.mapDerivedCategory :=
  isoWhiskerLeft (kInjectiveReplacement C) F.mapDerivedCategoryFactorsh.symm ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (asIso (kInjectiveReplacementAdjunction C).counit) F.mapDerivedCategory ≪≫
    F.mapDerivedCategory.leftUnitor

/-- For an exact functor, the map into its right derived image agrees with the inverse
localization comparison under `rightDerivedFunctorIsoMapDerivedCategory`. -/
@[reassoc]
lemma comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (K : HomotopyCategory C (.up ℤ)) :
    F.rightDerivedFunctorUnith.app K ≫
        F.rightDerivedFunctorIsoMapDerivedCategory.hom.app (Qh.obj K) =
      F.mapDerivedCategoryFactorsh.inv.app K := by
  simp only [rightDerivedFunctorUnith_app, rightDerivedFunctorIsoMapDerivedCategory,
    Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, Iso.symm_hom,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app,
    leftUnitor_hom_app, asIso_hom, rightDerivedFunctorIsoKInjectiveReplacement,
    Iso.refl_inv, NatTrans.id_app, rightDerivedFunctor, Functor.comp_obj,
    Category.comp_id]
  have h := F.mapDerivedCategoryFactorsh.inv.naturality
    ((kInjectiveReplacementAdjunction C).unit.app K)
  dsimp only [Functor.comp_map] at h
  rw [reassoc_of% h]
  simp only [Category.id_comp]
  rw [← Functor.map_comp_assoc]
  simp

variable (C) in
/-- The right derived functor of the identity functor is the identity functor. -/
def rightDerivedFunctorIdIso : (𝟭 C).rightDerivedFunctor ≅ 𝟭 (DerivedCategory C) :=
  (𝟭 C).rightDerivedFunctorIsoMapDerivedCategory ≪≫ mapDerivedCategoryIdIso C

variable (C) in
/-- The identification of the right derived functor of the identity with the identity is the
comparison with `(𝟭 C).mapDerivedCategory`, followed by Mathlib's `mapDerivedCategoryIdIso`. -/
lemma rightDerivedFunctorIdIso_hom :
    (rightDerivedFunctorIdIso C).hom =
      (𝟭 C).rightDerivedFunctorIsoMapDerivedCategory.hom ≫ (mapDerivedCategoryIdIso C).hom :=
  (rfl)

end CategoryTheory.Functor

namespace CategoryTheory.NatIso

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasKInjectiveResolutions C]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Isomorphic additive functors have isomorphic right derived functors. -/
def rightDerivedFunctor (e : F ≅ G) : F.rightDerivedFunctor ≅ G.rightDerivedFunctor :=
  isoWhiskerLeft (kInjectiveReplacement C)
    (isoWhiskerRight (NatIso.mapHomotopyCategory e (.up ℤ)) Qh)

/-- The comparison of right derived functors induced by an isomorphism is compatible with the
maps from complexes into their right derived images. -/
@[reassoc]
lemma comp_rightDerivedFunctor_hom_app (e : F ≅ G) (K : HomotopyCategory C (.up ℤ)) :
    F.rightDerivedFunctorUnith.app K ≫ (rightDerivedFunctor e).hom.app (Qh.obj K) =
      Qh.map ((NatIso.mapHomotopyCategory e (.up ℤ)).hom.app K) ≫
        G.rightDerivedFunctorUnith.app K := by
  simp only [Functor.rightDerivedFunctorUnith_app, rightDerivedFunctor,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    Functor.rightDerivedFunctorIsoKInjectiveReplacement, Iso.refl_inv, NatTrans.id_app,
    Functor.rightDerivedFunctor, Functor.comp_obj, Category.comp_id, ← Functor.map_comp]
  exact Qh.congr_map ((NatIso.mapHomotopyCategory e (.up ℤ)).hom.naturality _)

end CategoryTheory.NatIso
