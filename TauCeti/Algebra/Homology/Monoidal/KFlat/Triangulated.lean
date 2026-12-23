/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Shift
import TauCeti.Algebra.Homology.Bifunctor.Cone
import TauCeti.Algebra.Homology.Monoidal.Tensor.Shift
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Exactness of the unbounded derived tensor product

The signed shift comparison on `CochainComplex.kFlatTensor` takes cone triangles to
distinguished triangles. When the K-flat inclusion defines a left derivability
structure, the augmentation of a chosen resolution induces
`DerivedCategory.kFlatTensorIso`, transporting exactness to the second variable
of the derived tensor product. The derived braiding gives exactness in the first variable.
The comparison on any K-flat model and maps in either fixed factor commute with shifts.
With a K-flat fixed factor, the derived counit intertwines the derived and complex
shift comparisons in the other variable (`CochainComplex.derivedTensorCounit_shift₁_comm`
and `CochainComplex.derivedTensorCounit_shift₂_comm`).
The Koszul braiding exchanges the left and right shifts on complexes. This identifies
the first-variable shift with `CochainComplex.kFlatTensorShiftIso` on models, so the
two derived comparisons commute up to `(-1)^(m*n)` (`TauCeti.derivedTensorCommShift₂Int`).
To check a map between models, write it as a right fraction and resolve the
intermediate complex by a K-flat complex.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Pretriangulated
open CochainComplex DerivedCategory

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasDerivedCategory C] [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasTensor K L]

-- This follows the triangulated instance for derivedLimit in
-- TauCeti.Algebra.Category.ModuleCat.Tower.DerivedLimit, with the bifunctor cone comparison
-- playing the role of Mathlib’s CochainComplex.mappingCone.mapTrianglehIso.
/-- Tensoring on the left with a K-flat complex induces an exact functor on the derived
category with the signed shift comparison. -/
instance kFlatTensor_isTriangulated (P : CochainComplex C ℤ) [P.IsKFlat] :
    P.kFlatTensor.IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨K, L, f, ⟨e⟩⟩ := (mem_distTriang_iff T).mp hT
    let F := (MonoidalCategory.curriedTensor C).map₂CochainComplex.obj P
    refine isomorphic_distinguished _ (mappingCone_triangle_distinguished (F.map f)) _
      (P.kFlatTensor.mapTriangle.mapIso e ≪≫ (mapTriangleCompIso Q P.kFlatTensor).symm.app _ ≪≫
        (mapTriangleIso P.kFlatTensorModelIso).app _ ≪≫ (mapTriangleCompIso F Q).app _ ≪≫
        Q.mapTriangle.mapIso ((MonoidalCategory.curriedTensor C).mapBifunctorTriangleIso P f).symm)

end CochainComplex

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ W X Y Z : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory C] [HasDerivedCategory C]
  [(KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

open TauCeti

/-- Shift comparison for derived tensoring on the left, transported from a K-flat model. -/
instance derivedTensorCommShift (X : DerivedCategory C) :
    ((derivedTensor C).obj X).CommShift ℤ :=
  CommShift.ofIso X.kFlatTensorIso ℤ

/-- The comparison induced by the chosen resolution respects the shift comparison. -/
instance kFlatTensorIso_commShift (X : DerivedCategory C) :
    NatTrans.CommShift X.kFlatTensorIso.hom ℤ :=
  CommShift.ofIso_compatibility X.kFlatTensorIso ℤ

local notation "E" => leftDerivedTensorObjIsoKFlatTensor (derivedTensor C) (derivedTensorCounit C)

-- Resolving the vertex of a roof reduces both legs to maps of K-flat complexes.
private lemma commShift_map_between_models {P R : CochainComplex C ℤ} [P.IsKFlat] [R.IsKFlat]
    (f : Q.obj P ⟶ Q.obj R) :
    NatTrans.CommShift ((E P).inv ≫ (derivedTensor C).map f ≫ (E R).hom) ℤ := by
  obtain ⟨T, s, hs, g, rfl⟩ := right_fac f
  obtain ⟨U, π, hπ, hU⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions T
  have := (isIso_Q_map_iff_quasiIso C s).mp hs
  have hcomp : Q.map (π ≫ s) ≫ inv (Q.map s) ≫ Q.map g = Q.map (π ≫ g) := by
    simp
  have h : kFlatTensorMap (π ≫ s) ≫ (E P).inv ≫
      (derivedTensor C).map (inv (Q.map s) ≫ Q.map g) ≫ (E R).hom =
      kFlatTensorMap (π ≫ g) := by
    rw [← cancel_epi (E U).hom, ← leftDerivedTensorObjIsoKFlatTensor_naturality_assoc,
      Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, hcomp, leftDerivedTensorObjIsoKFlatTensor_naturality]
  rw [← IsIso.eq_inv_comp] at h
  rw [h]
  have := NatTrans.CommShift.of_isIso (kFlatTensorMap (π ≫ s)) ℤ
  infer_instance

/-- Changing the fixed left factor by any derived morphism respects shifts. -/
instance _root_.Quiver.Hom.derivedTensor_map_commShift
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    NatTrans.CommShift ((derivedTensor C).map f) ℤ := by
  have h : NatTrans.CommShift
      (X.kFlatTensorIso.hom ≫ (derivedTensor C).map f ≫ Y.kFlatTensorIso.inv) ℤ := by
    simpa only [kFlatTensorIso_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc] using
      commShift_map_between_models (X.kFlatTensorResolutionIso.hom ≫ f ≫
        Y.kFlatTensorResolutionIso.inv)
  have h' : NatTrans.CommShift (X.kFlatTensorIso.inv ≫
      (X.kFlatTensorIso.hom ≫ (derivedTensor C).map f ≫ Y.kFlatTensorIso.inv) ≫
        Y.kFlatTensorIso.hom) ℤ := inferInstance
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'

/-- The counit comparison on every K-flat model respects shifts. -/
instance _root_.CochainComplex.leftDerivedTensorObjIsoKFlatTensor_commShift
    (P : CochainComplex C ℤ) [P.IsKFlat] : NatTrans.CommShift (E P).hom ℤ := by
  have h := commShift_map_between_models (Q.obj P).kFlatTensorResolutionIso.hom
  have h' : NatTrans.CommShift ((Q.obj P).kFlatTensorIso.hom ≫ (E P).hom) ℤ := by
    simpa only [kFlatTensorIso_eq, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc] using h
  simpa only [Iso.inv_hom_id_assoc] using NatTrans.CommShift.comp
    (Q.obj P).kFlatTensorIso.inv ((Q.obj P).kFlatTensorIso.hom ≫ (E P).hom) ℤ

/-- Derived tensor is exact in its second variable. -/
instance derivedTensor_isTriangulated (X : DerivedCategory C) :
    ((derivedTensor C).obj X).IsTriangulated :=
  isTriangulated_of_iso X.kFlatTensorIso

/-- Shift comparison in the first variable via the derived braiding. -/
instance derivedTensorFlipObjCommShift (X : DerivedCategory C) :
    ((derivedTensor C).flip.obj X).CommShift ℤ :=
  CommShift.ofIso ((derivedTensorBraiding C).app X) ℤ

/-- The derived braiding respects the shift comparison in the varying argument. -/
instance derivedTensorBraiding_commShift (X : DerivedCategory C) :
    NatTrans.CommShift ((derivedTensorBraiding C).app X).hom ℤ :=
  CommShift.ofIso_compatibility ((derivedTensorBraiding C).app X) ℤ

/-- Changing the fixed right factor by any derived morphism respects shifts. -/
instance _root_.Quiver.Hom.derivedTensor_flip_map_commShift
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    NatTrans.CommShift ((derivedTensor C).flip.map f) ℤ := by
  rw [← NatIso.naturality_1 (derivedTensorBraiding C) f, ← Iso.app_inv, ← Iso.app_hom]
  infer_instance

/-- Derived tensor is exact in its first variable. -/
instance derivedTensor_flip_obj_isTriangulated (X : DerivedCategory C) :
    ((derivedTensor C).flip.obj X).IsTriangulated :=
  isTriangulated_of_iso ((derivedTensorBraiding C).app X)

open scoped MonoidalCategory

local notation "F" => derivedTensor C
local notation "α" => derivedTensorCounit C

/-- With K-flat left factor `R`, the derived tensor counit commutes with the shift
comparison in the second variable for every complex `P`. -/
@[reassoc]
lemma _root_.CochainComplex.derivedTensorCounit_shift₂_comm
    (R P : CochainComplex C ℤ) [R.IsKFlat] (m : ℤ) :
    ((F).obj (Q.obj R)).map ((Q.commShiftIso m).hom.app P) ≫
      (((F).obj (Q.obj R)).commShiftIso m).hom.app (Q.obj P) ≫
      (((α).app R).app P)⟦m⟧' =
    ((α).app R).app (P⟦m⟧) ≫ Q.map (mapBifunctorShift₂Iso R P
      (MonoidalCategory.curriedTensor C) m).hom ≫
      (Q.commShiftIso m).hom.app (R ⊗ P) := by
  -- Tensoring complexes is defined by totalizing the coefficient tensor bifunctor.
  simpa only [commShiftIso_comp_hom_app, Functor.comp_obj, Category.assoc, NatTrans.comp_app,
    whiskerLeft_app, leftDerivedTensorObjIsoKFlatTensor_hom_app_Q_comp,
    commShiftIso_map₂CochainComplex_hom_app] using!
      NatTrans.shift_app_comm (whiskerLeft Q (E R).hom ≫ R.kFlatTensorModelIso.hom) m P

/-- With K-flat right factor `R`, the derived tensor counit commutes with the shift
comparison in the first variable for every complex `P`. -/
@[reassoc]
lemma _root_.CochainComplex.derivedTensorCounit_shift₁_comm
    (P R : CochainComplex C ℤ) [R.IsKFlat] (m : ℤ) :
    ((F).map ((Q.commShiftIso m).hom.app P)).app (Q.obj R) ≫
      (((F).flip.obj (Q.obj R)).commShiftIso m).hom.app (Q.obj P) ≫
      (((α).app P).app R)⟦m⟧' =
    ((α).app (P⟦m⟧)).app R ≫ Q.map (mapBifunctorShift₁Iso P R
      (MonoidalCategory.curriedTensor C) m).hom ≫
      (Q.commShiftIso m).hom.app (P ⊗ R) := by
  let b := (derivedTensorBraiding C).app (Q.obj R)
  rw [← cancel_epi (b.hom.app (Q.obj (P⟦m⟧)))]
  have hb := b.hom.naturality ((Q.commShiftIso m).hom.app P)
  simp only [flip_obj_map, Functor.comp_obj] at hb
  rw [← reassoc_of% hb, ← NatTrans.shift_app_comm_assoc b.hom, ← Functor.map_comp]
  simp only [b, Iso.app_hom, derivedTensorBraiding_hom_app_app_comp_counit,
    derivedTensorBraiding_hom_app_app_comp_counit_assoc]
  rw [Functor.map_comp, R.derivedTensorCounit_shift₂_comm_assoc P m]
  have h := (Q.commShiftIso m).hom.naturality (β_ R P).hom
  simp only [Functor.comp_map] at h
  rw [← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, braiding_eq_tensorBraiding,
    braiding_eq_tensorBraiding, mapBifunctorShift₂Iso_hom_comp_tensorBraiding]

/-- The first-variable shift of derived tensor agrees on a K-flat representative
with the shift of the model, via the derived counit. -/
lemma _root_.CochainComplex.derivedTensor_map_comp_commShiftIso₁_hom
    (P : CochainComplex C ℤ) [P.IsKFlat] (m : ℤ) :
    (F).map ((Q.commShiftIso m).hom.app P) ≫ ((F).commShiftIso₁ (Q.obj P) m).hom =
      (E (P⟦m⟧)).hom ≫ (P.kFlatTensorShiftIso m).hom ≫
        whiskerRight (E P).inv (CategoryTheory.shiftFunctor _ m) := by
  ext Y
  rw [← cancel_epi (((F).obj (Q.obj (P⟦m⟧))).map Y.kFlatTensorResolutionIso.hom),
    NatTrans.naturality, NatTrans.naturality]
  let R := Y.kFlatTensorResolution.X₁.obj
  refine congrArg (· ≫ _) ?_
  rw [← cancel_mono ((((α).app P).app R)⟦m⟧')]
  simp only [NatTrans.comp_app, commShiftIso₁_hom_app, Category.assoc, whiskerRight_app]
  rw [← leftDerivedTensorObjIsoKFlatTensor_hom_app_Q_comp F α P R,
    ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  -- The monoidal tensor of cochain complexes is HomologicalComplex.tensorObj.
  simpa [R, kFlatTensorShiftIso_hom_app_Q, ← Functor.map_comp] using!
    P.derivedTensorCounit_shift₁_comm R m

/-- The two shift comparisons of the derived tensor product commute up to `(-1)^(m*n)`. -/
instance _root_.TauCeti.derivedTensorCommShift₂Int : (F).CommShift₂Int where
  comm X Y m n := by
    let := shiftFunctorCommShift (DerivedCategory C) m
    suffices NatTrans.CommShift ((F).commShiftIso₁ X m).hom ℤ from
      ((F).commShift_commShiftIso₁_hom_iff X m).mp this Y n
    let e := X.kFlatTensorResolutionIso
    let P := X.kFlatTensorResolution.X₁.obj
    have h := (F).commShiftIso₁_hom_naturality e.hom m
    have h' := (F).map ((Q.commShiftIso m).hom.app P) ≫= h
    rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc,
      derivedTensor_map_comp_commShiftIso₁_hom, ← IsIso.eq_inv_comp] at h'
    rw [h']
    have := P.kFlatTensorShiftIso_commShift m
    have := NatTrans.CommShift.of_isIso
      ((F).map ((Q.commShiftIso m).hom.app P ≫ e.hom⟦m⟧')) ℤ
    infer_instance

end DerivedCategory
