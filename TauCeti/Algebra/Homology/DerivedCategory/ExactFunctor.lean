/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Homology of the functor induced by an exact functor on derived categories

An exact functor `F : C₁ ⥤ C₂` between abelian categories induces a functor
`F.mapDerivedCategory : D(C₁) ⥤ D(C₂)`. Taking homology commutes with it: the homology in degree
`n` of `F.mapDerivedCategory.obj K` is `F` applied to the homology of `K`
(`CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso`). This is the derived-category
form of `CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`; it shows for instance
that derived restriction of module sheaves to an open subscheme preserves quasi-coherence of
homology sheaves. In particular `F.mapDerivedCategory.obj K` is zero exactly when `F` kills every
cohomology object of `K` (`CategoryTheory.Functor.isZero_mapDerivedCategory_obj_iff`), and for an
object `X` of `C₁` placed in one degree it is zero exactly when `F.obj X` is
(`CategoryTheory.Functor.isZero_mapDerivedCategory_singleFunctor_obj_iff`).

Consequently `F.mapDerivedCategory` is `t`-exact for the canonical `t`-structures
`DerivedCategory.TStructure.t` (`CategoryTheory.Functor.tExact_mapDerivedCategory`): it sends
complexes with homology concentrated in degrees `≤ n` (or `≥ n`) to such complexes. When `F` is
moreover faithful, so that it reflects zero objects, the converse holds as well
(`CategoryTheory.Functor.isLE_mapDerivedCategory_obj_iff`,
`CategoryTheory.Functor.isGE_mapDerivedCategory_obj_iff`).

The induced functor restricts to the bounded below derived categories because it is
`t`-exact (`CategoryTheory.Functor.mapDerivedCategoryPlus`). Its inclusion into the original
derived category commutes with the original derived functor, and it is induced by the map of
the bounded below homotopy categories after localization.

The bounded below construction is adapted from Paul-Lez/HodgeConjecture, PR 184, commit
8e2c6e031559b77a70734c30de60f6df95fc7eba,
`HodgeConjecture/Mathlib/Algebra/Homology/DerivedCategory/ExactFunctorPlus.lean`.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

namespace CategoryTheory.Functor

variable (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The homology of the functor induced by an exact functor `F` on derived categories is `F`
applied to homology. -/
noncomputable def mapDerivedCategoryCompHomologyFunctorIso (n : ℤ) :
    F.mapDerivedCategory ⋙ homologyFunctor C₂ n ≅ homologyFunctor C₁ n ⋙ F :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (Q ⋙ F.mapDerivedCategory ⋙ homologyFunctor C₂ n) (Q ⋙ homologyFunctor C₁ n ⋙ F) _ _
    ((associator _ _ _).symm ≪≫ isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (homologyFunctorFactors C₂ n) ≪≫
      F.mapHomologicalComplexCompHomologyFunctorIso _ n ≪≫
      isoWhiskerRight (homologyFunctorFactors C₁ n).symm F ≪≫ associator _ _ _)

/-- On a complex, `mapDerivedCategoryCompHomologyFunctorIso` is the comparison of homology of
complexes `CategoryTheory.ShortComplex.mapHomologyIso`, up to the identifications of homology in
the derived category with homology of complexes. -/
@[simp]
lemma mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj (n : ℤ) (K : CochainComplex C₁ ℤ) :
    (F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app (Q.obj K) =
      (homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (homologyFunctorFactors C₂ n).hom.app _ ≫ ((K.sc n).mapHomologyIso F).hom ≫
          F.map ((homologyFunctorFactors C₁ n).inv.app K) := by
  simp [mapDerivedCategoryCompHomologyFunctorIso, Localization.liftNatTrans_app]

/-- The homology of `F.mapDerivedCategory.obj K` vanishes in every degree where that of `K`
does. -/
lemma isZero_homologyFunctor_obj_mapDerivedCategory_obj {K : DerivedCategory C₁} {i : ℤ}
    (h : IsZero ((homologyFunctor C₁ i).obj K)) :
    IsZero ((homologyFunctor C₂ i).obj (F.mapDerivedCategory.obj K)) :=
  (F.map_isZero h).of_iso ((F.mapDerivedCategoryCompHomologyFunctorIso i).app K)

/-- `F.mapDerivedCategory.obj K` is zero exactly when `F` kills every cohomology object of `K`. -/
lemma isZero_mapDerivedCategory_obj_iff (K : DerivedCategory C₁) :
    IsZero (F.mapDerivedCategory.obj K) ↔ ∀ n : ℤ, IsZero (F.obj ((homologyFunctor C₁ n).obj K)) :=
  (isZero_iff_forall_isZero_homologyFunctor_obj _).trans
    (forall_congr' fun n ↦ ((F.mapDerivedCategoryCompHomologyFunctorIso n).app K).isZero_iff)

/-- The image under `F.mapDerivedCategory` of an object `X` of `C₁` placed in degree `n` is zero
exactly when `F.obj X` is. -/
lemma isZero_mapDerivedCategory_singleFunctor_obj_iff (X : C₁) (n : ℤ) :
    IsZero (F.mapDerivedCategory.obj ((singleFunctor C₁ n).obj X)) ↔ IsZero (F.obj X) :=
  ((F.mapDerivedCategorySingleFunctor n).app X).isZero_iff.trans
    ⟨IsZero.of_full_of_faithful_of_isZero (singleFunctor C₂ n) _, (singleFunctor C₂ n).map_isZero⟩

/-- The functor induced by an exact functor on derived categories is `t`-exact for the canonical
`t`-structures: it preserves the complexes whose homology vanishes in degrees `> n`, and those
whose homology vanishes in degrees `< n`. -/
instance tExact_mapDerivedCategory : F.mapDerivedCategory.TExact TStructure.t TStructure.t where
  rightTExact := .mk _ _ _ fun K _ ↦ (isLE_iff _ _).2 fun _ hi ↦
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj (K.isZero_of_isLE 0 _ hi)
  leftTExact := .mk _ _ _ fun K _ ↦ (isGE_iff _ _).2 fun _ hi ↦
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj (K.isZero_of_isGE 0 _ hi)

/-- An exact functor induces a functor between bounded below derived categories. -/
noncomputable abbrev mapDerivedCategoryPlus : DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂ :=
  (DerivedCategory.TStructure.t (C := C₂)).plus.lift
    (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory) (by
      intro K
      obtain ⟨n, hK⟩ := K.property
      have : (DerivedCategory.Plus.ι.obj K).IsGE n := hK
      exact ⟨n, F.mapDerivedCategory.isGE_obj DerivedCategory.TStructure.t
        DerivedCategory.TStructure.t _ n⟩)

/-- After inclusion, the bounded below functor agrees with the original derived functor. -/
noncomputable def mapDerivedCategoryPlusCompι :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory :=
  (DerivedCategory.TStructure.t (C := C₂)).plus.liftCompιIso _ _

/-- Inclusion identifies the object action with the unbounded derived functor. -/
@[simp]
lemma ι_obj_mapDerivedCategoryPlus_obj (K : DerivedCategory.Plus C₁) :
    DerivedCategory.Plus.ι.obj (F.mapDerivedCategoryPlus.obj K) =
      F.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj K) := rfl

/-- Inclusion identifies the map action with the unbounded derived functor. -/
@[simp]
lemma ι_map_mapDerivedCategoryPlus_map {K L : DerivedCategory.Plus C₁} (f : K ⟶ L) :
    DerivedCategory.Plus.ι.map (F.mapDerivedCategoryPlus.map f) =
      F.mapDerivedCategory.map (DerivedCategory.Plus.ι.map f) := rfl

/-- The inclusion comparison has identity forward components. -/
@[simp]
lemma mapDerivedCategoryPlusCompι_hom_app (K : DerivedCategory.Plus C₁) :
    F.mapDerivedCategoryPlusCompι.hom.app K = 𝟙 _ := by
  simp [mapDerivedCategoryPlusCompι, ObjectProperty.liftCompιIso]

/-- The inclusion comparison has identity inverse components. -/
@[simp]
lemma mapDerivedCategoryPlusCompι_inv_app (K : DerivedCategory.Plus C₁) :
    F.mapDerivedCategoryPlusCompι.inv.app K = 𝟙 _ := by
  simp [mapDerivedCategoryPlusCompι, ObjectProperty.liftCompιIso]

/-- The functor induced by an exact functor on bounded below derived categories
agrees with the map of bounded below homotopy categories after localization. -/
noncomputable def mapDerivedCategoryPlusFactorsh :
    DerivedCategory.Plus.Qh ⋙ F.mapDerivedCategoryPlus ≅
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  -- liftCompιIso, QhCompιIsoιCompQh and mapHomotopyCategoryPlusCompι are Iso.refl _,
  -- so the whiskered comparison has the required type definitionally.
  ((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (HomotopyCategory.Plus.ι C₁) F.mapDerivedCategoryFactorsh)

/-- Inclusion identifies the hom component of the bounded below localization comparison. -/
@[simp]
lemma ι_map_mapDerivedCategoryPlusFactorsh_hom_app (K : HomotopyCategory.Plus C₁) :
    (F.mapDerivedCategoryPlusFactorsh.hom.app K).hom =
      F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.Plus.ι C₁).obj K) := by
  have h : whiskerRight F.mapDerivedCategoryPlusFactorsh.hom DerivedCategory.Plus.ι =
      whiskerLeft (HomotopyCategory.Plus.ι C₁) F.mapDerivedCategoryFactorsh.hom := by
    unfold mapDerivedCategoryPlusFactorsh
    change ((Functor.whiskeringRight (HomotopyCategory.Plus C₁) (DerivedCategory.Plus C₂)
      (DerivedCategory C₂)).obj DerivedCategory.Plus.ι).map
      (((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimage
        _) = _
    rw [Functor.FullyFaithful.map_preimage]
    rfl
  exact NatTrans.congr_app h K

/-- Inclusion identifies the inv component of the bounded below localization comparison. -/
@[simp]
lemma ι_map_mapDerivedCategoryPlusFactorsh_inv_app (K : HomotopyCategory.Plus C₁) :
    (F.mapDerivedCategoryPlusFactorsh.inv.app K).hom =
      F.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.Plus.ι C₁).obj K) := by
  have h : whiskerRight F.mapDerivedCategoryPlusFactorsh.inv DerivedCategory.Plus.ι =
      whiskerLeft (HomotopyCategory.Plus.ι C₁) F.mapDerivedCategoryFactorsh.inv := by
    unfold mapDerivedCategoryPlusFactorsh
    change ((Functor.whiskeringRight (HomotopyCategory.Plus C₁) (DerivedCategory.Plus C₂)
      (DerivedCategory C₂)).obj DerivedCategory.Plus.ι).map
      (((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimage
        _) = _
    rw [Functor.FullyFaithful.map_preimage]
    rfl
  exact NatTrans.congr_app h K

/-- The bounded below localization comparison is the original comparison after inclusion. -/
@[reassoc]
lemma whiskerRight_mapDerivedCategoryPlusFactorsh_hom_ι :
    whiskerRight F.mapDerivedCategoryPlusFactorsh.hom DerivedCategory.Plus.ι =
      (associator _ _ _ ≪≫
      isoWhiskerLeft _ F.mapDerivedCategoryPlusCompι ≪≫
      (associator _ _ _).symm ≪≫
      isoWhiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh C₁) _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ F.mapDerivedCategoryFactorsh ≪≫
      (associator _ _ _).symm ≪≫
      isoWhiskerRight F.mapHomotopyCategoryPlusCompι.symm _ ≪≫
      associator _ _ _ ≪≫
      isoWhiskerLeft _ (DerivedCategory.Plus.QhCompιIsoιCompQh C₂).symm ≪≫
      (associator _ _ _).symm).hom := by
  unfold mapDerivedCategoryPlusFactorsh
  -- Whiskering right is the map on transformations of the fully faithful inclusion.
  change ((Functor.whiskeringRight (HomotopyCategory.Plus C₁) (DerivedCategory.Plus C₂)
    (DerivedCategory C₂)).obj DerivedCategory.Plus.ι).map
    (((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimage
      _) = _
  rw [Functor.FullyFaithful.map_preimage]
  ext K
  simp only [whiskeringRight_obj_obj, comp_obj, ObjectProperty.ι_obj, isoWhiskerLeft_hom,
    whiskerLeft_app, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom, NatTrans.comp_app,
    associator_hom_app, associator_inv_app, whiskerRight_app, mapHomotopyCategory_obj,
    Category.comp_id, Category.id_comp, mapDerivedCategoryPlusCompι, mapDerivedCategoryPlus,
    DerivedCategory.Plus.QhCompιIsoιCompQh, Functor.mapHomotopyCategoryPlusCompι,
    ObjectProperty.liftCompιIso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
  -- These identities have definitionally equal but syntactically different objects;
  -- erw matches through the inclusion comparisons where rw cannot.
  erw [Functor.map_id, Category.id_comp, Functor.map_id, Category.comp_id, Category.comp_id]

/-- An exact functor induces an additive functor on bounded below derived categories. -/
instance : F.mapDerivedCategoryPlus.Additive := by
  unfold mapDerivedCategoryPlus
  infer_instance

/-- The homology of `F.mapDerivedCategory.obj K` vanishes exactly where that of `K` does, for a
faithful exact functor `F`. -/
@[simp]
lemma isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff [F.Faithful]
    (K : DerivedCategory C₁) (i : ℤ) :
    IsZero ((homologyFunctor C₂ i).obj (F.mapDerivedCategory.obj K)) ↔
      IsZero ((homologyFunctor C₁ i).obj K) := by
  refine ⟨fun h ↦ ?_, F.isZero_homologyFunctor_obj_mapDerivedCategory_obj⟩
  replace h := h.of_iso ((F.mapDerivedCategoryCompHomologyFunctorIso i).app K).symm
  exact F.isZero_of_isZero_obj h

/-- A faithful exact functor `F` preserves and reflects complexes whose homology vanishes in
degrees `> n`: `F.mapDerivedCategory.obj K` is `≤ n` for the canonical `t`-structure if and only if
`K` is. -/
@[simp]
lemma isLE_mapDerivedCategory_obj_iff [F.Faithful] (K : DerivedCategory C₁) (n : ℤ) :
    (F.mapDerivedCategory.obj K).IsLE n ↔ K.IsLE n := by
  simp only [isLE_iff, isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff]

/-- A faithful exact functor `F` preserves and reflects complexes whose homology vanishes in
degrees `< n`: `F.mapDerivedCategory.obj K` is `≥ n` for the canonical `t`-structure if and only if
`K` is. -/
@[simp]
lemma isGE_mapDerivedCategory_obj_iff [F.Faithful] (K : DerivedCategory C₁) (n : ℤ) :
    (F.mapDerivedCategory.obj K).IsGE n ↔ K.IsGE n := by
  simp only [isGE_iff, isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff]

end CategoryTheory.Functor
