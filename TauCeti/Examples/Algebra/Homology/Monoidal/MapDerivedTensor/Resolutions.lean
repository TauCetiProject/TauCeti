/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Identity
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Resolutions

/-!
# The identity functor and the derived tensor comparison

Supply an arbitrary functorial K-flat resolution and check that the identity functor's
comparison is the identity after the canonical identifications of its induced functors.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

private def idCochainTensorIso :
    uncurry.obj (MonoidalCategory.curriedTensor (CochainComplex C ℤ)) ⋙
        (𝟭 C).mapHomologicalComplex (.up ℤ) ≅
      ((𝟭 C).mapHomologicalComplex (.up ℤ)).prod ((𝟭 C).mapHomologicalComplex (.up ℤ)) ⋙
        uncurry.obj (MonoidalCategory.curriedTensor (CochainComplex C ℤ)) :=
  (uncurryObjCompIso _ _).symm ≪≫ uncurry.mapIso TauCeti.identityCochainComparison

private def idDerivedTensorIso :
    MapDerivedTensor.source (𝟭 C) ≅ MapDerivedTensor.target (𝟭 C) :=
  (uncurryObjCompIso _ _).symm ≪≫ uncurry.mapIso TauCeti.identityDerivedComparison.symm

variable (P : CochainComplex C ℤ ⥤ CochainComplex C ℤ) (ε : P ⟶ 𝟭 _)
  [∀ K, QuasiIso (ε.app K)] [∀ K, (P.obj K).IsKFlat]

local instance (K : CochainComplex C ℤ) :
    CochainComplex.IsKFlat (((𝟭 C).mapHomologicalComplex (.up ℤ)).obj (P.obj K)) :=
  by
    let e : ((𝟭 C).mapHomologicalComplex (.up ℤ)).obj (P.obj K) ≅ P.obj K :=
      (mapHomologicalComplexIdIso C (.up ℤ)).app (P.obj K)
    exact CochainComplex.isKFlat_of_iso e.symm

example : MapDerivedTensor.source (𝟭 C) ≅ MapDerivedTensor.target (𝟭 C) :=
  (𝟭 C).mapDerivedTensorIso idCochainTensorIso P ε

example (P' : CochainComplex C ℤ ⥤ CochainComplex C ℤ) (ε' : P' ⟶ 𝟭 _)
    [∀ K, QuasiIso (ε'.app K)] [∀ K, (P'.obj K).IsKFlat] :
    (𝟭 C).mapDerivedTensorIso idCochainTensorIso P ε =
      (𝟭 C).mapDerivedTensorIso idCochainTensorIso P' ε' :=
  (𝟭 C).mapDerivedTensorIso_eq idCochainTensorIso P ε P' ε'

private lemma id_comparison_app_resolution (K L : CochainComplex C ℤ) :
    ((𝟭 C).mapDerivedTensorIso idCochainTensorIso P ε).app
        (DerivedCategory.Q.obj (P.obj K), DerivedCategory.Q.obj L) =
      idDerivedTensorIso.app (DerivedCategory.Q.obj (P.obj K), DerivedCategory.Q.obj L) := by
  rw [mapDerivedTensorIso_app_of_isKFlat]
  -- The inverse of the K-flat comparison is the canonical comparison, so the identity law applies.
  have h := congr(($(mapDerivedTensorComparison_id (C := C)).app
    (DerivedCategory.Q.obj (P.obj K))).app (DerivedCategory.Q.obj L))
  rw [mapDerivedTensorComparison_app_app_of_isKFlat_left_of_isKFlat_map] at h
  have hi : (idDerivedTensorIso.app (DerivedCategory.Q.obj (P.obj K),
      DerivedCategory.Q.obj L)).inv =
      ((TauCeti.identityDerivedComparison (C := C)).hom.app
        (DerivedCategory.Q.obj (P.obj K))).app (DerivedCategory.Q.obj L) := by
    simp [idDerivedTensorIso]
  apply Iso.ext
  rw [← cancel_mono (idDerivedTensorIso.app (DerivedCategory.Q.obj (P.obj K),
    DerivedCategory.Q.obj L)).inv, Iso.hom_inv_id, hi, ← h, MapDerivedTensor.kFlatIso_hom]
  simp [idCochainTensorIso]

example : (𝟭 C).mapDerivedTensorIso idCochainTensorIso P ε = idDerivedTensorIso := by
  apply Iso.ext
  apply Localization.natTrans_ext (DerivedCategory.Q.prod DerivedCategory.Q)
    ((quasiIso C (.up ℤ)).prod (quasiIso C (.up ℤ)))
  rintro ⟨K, L⟩
  let a : (DerivedCategory.Q.obj (P.obj K), DerivedCategory.Q.obj L) ≅
      (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) :=
    (asIso (DerivedCategory.Q.map (ε.app K))).prod (Iso.refl _)
  simp only [Functor.prod_obj]
  rw [← cancel_epi ((MapDerivedTensor.source (𝟭 C)).map a.hom),
    ((𝟭 C).mapDerivedTensorIso idCochainTensorIso P ε).hom.naturality a.hom,
    idDerivedTensorIso.hom.naturality a.hom]
  simp only [← Iso.app_hom, id_comparison_app_resolution]
