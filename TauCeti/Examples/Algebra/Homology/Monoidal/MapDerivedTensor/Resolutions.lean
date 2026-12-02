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

The canonical comparison of the identity functor is invertible, directly by the identity law and
also from an arbitrary functorial K-flat resolution. The resulting isomorphism on the product of
the derived categories is the identity after the canonical identifications of the induced functors.
An isomorphism computed by a functorial K-flat resolution agrees with it.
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

omit [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C] in
private lemma cochainComparison_idCochainTensorIso :
    MapDerivedTensor.cochainComparison (𝟭 C) idCochainTensorIso =
      (TauCeti.identityCochainComparison (C := C)).inv := by
  ext K L : 4
  simp [idCochainTensorIso]

private instance : IsIso ((𝟭 C).mapDerivedTensorComparison
    (MapDerivedTensor.cochainComparison (𝟭 C) idCochainTensorIso)) := by
  rw [cochainComparison_idCochainTensorIso]
  infer_instance

example : (𝟭 C).mapDerivedTensorIso idCochainTensorIso = idDerivedTensorIso := by
  apply Iso.ext_inv
  ext X
  simp [cochainComparison_idCochainTensorIso, idDerivedTensorIso]

variable (P : CochainComplex C ℤ ⥤ CochainComplex C ℤ) (ε : P ⟶ 𝟭 _)
  [∀ K, QuasiIso (ε.app K)] [∀ K, (P.obj K).IsKFlat]

local instance (K : CochainComplex C ℤ) [K.IsKFlat] :
    CochainComplex.IsKFlat (((𝟭 C).mapHomologicalComplex (.up ℤ)).obj K) :=
  CochainComplex.isKFlat_of_iso (K := K) ((mapHomologicalComplexIdIso C (.up ℤ)).app K).symm

include ε in
-- A functorial K-flat resolution supplies the replacements of the pointwise criterion.
example : IsIso ((𝟭 C).mapDerivedTensorComparison
    (MapDerivedTensor.cochainComparison (𝟭 C) idCochainTensorIso)) :=
  isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map _ _ fun K ↦
    ⟨P.obj K, ε.app K, inferInstance, inferInstance, fun _ _ ↦ inferInstance⟩

-- The comparison is computed on every pair of complexes by the functorial resolution.
example (K L : CochainComplex C ℤ) :
    let a : (DerivedCategory.Q.obj (P.obj K), DerivedCategory.Q.obj L) ≅
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) :=
      (asIso (DerivedCategory.Q.map (ε.app K))).prod (Iso.refl _)
    ((𝟭 C).mapDerivedTensorIso idCochainTensorIso).app
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
      ((MapDerivedTensor.source (𝟭 C)).mapIso a).symm ≪≫
        MapDerivedTensor.kFlatIso (𝟭 C) idCochainTensorIso (P.obj K) L ≪≫
          (MapDerivedTensor.target (𝟭 C)).mapIso a :=
  (𝟭 C).mapDerivedTensorIso_app_Q idCochainTensorIso (ε.app K) L

include ε in
-- Every isomorphism given by the K-flat comparison on the resolution is the canonical one.
example (e : MapDerivedTensor.source (𝟭 C) ≅ MapDerivedTensor.target (𝟭 C))
    (he : ∀ K L : CochainComplex C ℤ,
      e.app (DerivedCategory.Q.obj (P.obj K), DerivedCategory.Q.obj L) =
        MapDerivedTensor.kFlatIso (𝟭 C) idCochainTensorIso (P.obj K) L) :
    e = (𝟭 C).mapDerivedTensorIso idCochainTensorIso :=
  (𝟭 C).mapDerivedTensorIso_unique idCochainTensorIso e fun K ↦
    ⟨P.obj K, ε.app K, inferInstance, inferInstance, inferInstance, he K⟩
