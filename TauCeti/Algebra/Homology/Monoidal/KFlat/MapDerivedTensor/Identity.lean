/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Identity

/-!
# The canonical derived tensor comparison for the identity functor

For the structural cochain comparison `TauCeti.cochainTensorIdIso.hom`, the canonical
comparison for the identity functor equals the structural comparison induced by
`mapDerivedCategoryIdIso`. In particular, for this choice of cochain comparison it is invertible
without any chosen resolution.
Both the cochain and derived structural isomorphisms specialize
`Functor.bifunctorCompIsoOfIsoId`.

The identity law adapts the counit-naturality argument in
[Tau Ceti PR #47483](https://github.com/TauCetiProject/TauCeti/pull/47483), itself adapted
from [PR #47457](https://github.com/TauCetiProject/TauCeti/pull/47457).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

namespace TauCeti

/-- The structural identity isomorphism on the derived tensor bifunctor, oriented like
`Functor.mapDerivedTensorComparison`. -/
def derivedTensorIdIso : derivedTensorOfMap (𝟭 C) ≅ mapDerivedTensor (𝟭 C) :=
  (TauCeti.derivedTensor C).bifunctorCompIsoOfIsoId (mapDerivedCategoryIdIso C)

/-- Component formula for the structural identity isomorphism on derived tensors. -/
@[simp]
lemma derivedTensorIdIso_hom_app_app (X Y : DerivedCategory C) :
    ((derivedTensorIdIso (C := C)).hom.app X).app Y =
      ((derivedTensor C).map ((mapDerivedCategoryIdIso C).hom.app X)).app _ ≫
        ((derivedTensor C).obj X).map ((mapDerivedCategoryIdIso C).hom.app Y) ≫
        (mapDerivedCategoryIdIso C).inv.app (((derivedTensor C).obj X).obj Y) := by
  simp [derivedTensorIdIso]

/-- Component formula for the inverse structural identity isomorphism on derived tensors. -/
@[simp]
lemma derivedTensorIdIso_inv_app_app (X Y : DerivedCategory C) :
    ((derivedTensorIdIso (C := C)).inv.app X).app Y =
      (mapDerivedCategoryIdIso C).hom.app (((derivedTensor C).obj X).obj Y) ≫
        ((derivedTensor C).obj X).map ((mapDerivedCategoryIdIso C).inv.app Y) ≫
        ((derivedTensor C).map ((mapDerivedCategoryIdIso C).inv.app X)).app _ := by
  simp [derivedTensorIdIso]

end TauCeti

namespace CategoryTheory.Functor

/-- The canonical comparison for the identity functor and the structural cochain comparison
`TauCeti.cochainTensorIdIso.hom` is the structural identity isomorphism on the derived
category. -/
@[simp]
lemma mapDerivedTensorComparison_id :
    (𝟭 C).mapDerivedTensorComparison (TauCeti.cochainTensorIdIso (C := C)).hom =
      (TauCeti.derivedTensorIdIso (C := C)).hom := by
  symm
  apply mapDerivedTensorComparison_unique
  intro K L
  let e := mapHomologicalComplexIdIso C (.up ℤ)
  let T := TauCeti.derivedTensor C
  let ε := TauCeti.derivedTensorCounit C
  -- First transport the tensor counit along the derived identity isomorphism.
  have h₁ :
      (𝟭 C).mapDerivedCategory.map ((ε.app K).app L) ≫
          (mapDerivedCategoryIdIso C).hom.app (DerivedCategory.Q.obj (K ⊗ L)) =
        (mapDerivedCategoryIdIso C).hom.app
          ((T.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L)) ≫
          (ε.app K).app L :=
    (mapDerivedCategoryIdIso C).hom.naturality ((ε.app K).app L)
  -- Then apply tensor counit naturality in both cochain variables.
  have h₂ := TauCeti.derivedTensorCounit_naturality (K' := K) (L' := L)
    (e.hom.app K) (e.hom.app L)
  -- The one interchange needed: the tensor transformation induced by `Q.map (e.hom.app K)` is
  -- natural with respect to the second-input factorization map.
  have h₃ :
      (T.map (DerivedCategory.Q.map (e.hom.app K))).app
          ((𝟭 C).mapDerivedCategory.obj (DerivedCategory.Q.obj L)) ≫
        (T.obj (DerivedCategory.Q.obj K)).map ((𝟭 C).mapDerivedCategoryFactors.hom.app L) =
      (T.obj (DerivedCategory.Q.obj (((𝟭 C).mapHomologicalComplex (.up ℤ)).obj K))).map
          ((𝟭 C).mapDerivedCategoryFactors.hom.app L) ≫
        (T.map (DerivedCategory.Q.map (e.hom.app K))).app
          (DerivedCategory.Q.obj (((𝟭 C).mapHomologicalComplex (.up ℤ)).obj L)) :=
    ((T.map (DerivedCategory.Q.map (e.hom.app K))).naturality _).symm
  dsimp only [T, ε, e] at h₁ h₂ h₃
  rw [← cancel_mono ((mapDerivedCategoryIdIso C).hom.app
    (DerivedCategory.Q.obj (K ⊗ L)))]
  simp only [TauCeti.derivedTensorIdIso_hom_app_app, Category.assoc]
  rw [h₁]
  simp only [Category.assoc, derivedTensorOfMapToCochain_app_app,
    mapDerivedCategoryIdIso_hom_app, TauCeti.cochainTensorIdIso_hom_app_app, Functor.map_comp,
    NatTrans.comp_app, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% h₃]
  simp [h₂]

/-- The canonical comparison for the identity functor and the structural cochain comparison
`TauCeti.cochainTensorIdIso.hom` is invertible on the entire derived category. -/
instance isIso_mapDerivedTensorComparison_id : IsIso ((𝟭 C).mapDerivedTensorComparison
    (TauCeti.cochainTensorIdIso (C := C)).hom) := by
  rw [mapDerivedTensorComparison_id]
  infer_instance

end CategoryTheory.Functor
