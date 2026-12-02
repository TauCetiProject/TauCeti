/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Basic
public import TauCeti.CategoryTheory.Functor.Currying

/-!
# Exact functors and derived tensor products

Let `F` be an exact additive functor and let `χ` be a natural isomorphism, on the product of the
categories of unbounded cochain complexes, between the image of the tensor product and the tensor
product of the images. When the canonical comparison `Functor.mapDerivedTensorComparison` of the
associated cochain map `MapDerivedTensor.cochainComparison` is invertible, its inverse is a natural
isomorphism `Functor.mapDerivedTensorIso` on the product of the derived categories. This is the
form of the comparison used when passing from modules to associated sheaves on an affine scheme.

Invertibility holds as soon as every complex has a quasi-isomorphic replacement whose image is
K-flat, by `isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map`. In particular it
holds for a functorial resolution with K-flat images. The isomorphism itself does not depend on
such a choice. A resolution which is K-flat before and after applying `F` computes it
(`Functor.mapDerivedTensorIso_app_Q`) and characterizes it (`Functor.mapDerivedTensorIso_unique`).
Only the first variable is resolved; the second complex is arbitrary and unbounded.

## References

* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX).
* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w₁ w₂

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D] [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]

namespace CategoryTheory.Functor

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

namespace MapDerivedTensor

/-- Apply the exact derived functor after the derived tensor product. -/
abbrev source : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory D :=
  uncurry.obj (TauCeti.derivedTensor C) ⋙ F.mapDerivedCategory

/-- Tensor the two images under the exact derived functor. -/
abbrev target : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory D :=
  F.mapDerivedCategory.prod F.mapDerivedCategory ⋙ uncurry.obj (TauCeti.derivedTensor D)

variable (χ : uncurry.obj (MonoidalCategory.curriedTensor (CochainComplex C ℤ)) ⋙
    F.mapHomologicalComplex (.up ℤ) ≅
  (F.mapHomologicalComplex (.up ℤ)).prod (F.mapHomologicalComplex (.up ℤ)) ⋙
    uncurry.obj (MonoidalCategory.curriedTensor (CochainComplex D ℤ)))

/-- The natural map with components `F(K) ⊗ F(L) ⟶ F(K ⊗ L)` given by the inverse of a cochain
tensor comparison on the product category. This is the input of
`Functor.mapDerivedTensorComparison`. -/
def cochainComparison :
    (((whiskeringLeft₂ (CochainComplex D ℤ)).obj (F.mapHomologicalComplex (.up ℤ))).obj
      (F.mapHomologicalComplex (.up ℤ))).obj
        (MonoidalCategory.curriedTensor (CochainComplex D ℤ)) ⟶
    MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
      (whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ)) :=
  whiskeringLeft₂HomEquiv.symm (χ.inv ≫ (uncurryObjCompIso _ _).inv)

omit [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C] [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- The components of `cochainComparison` are those of the inverse of the given comparison. -/
@[simp]
lemma cochainComparison_app_app (K L : CochainComplex C ℤ) :
    ((cochainComparison F χ).app K).app L = χ.inv.app (K, L) := by
  simp [cochainComparison]

omit [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C] [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- The cochain map associated to a cochain tensor isomorphism is invertible. -/
instance : IsIso (cochainComparison F χ) := by
  have (K : CochainComplex C ℤ) : IsIso ((cochainComparison F χ).app K) := by
    have (L : CochainComplex C ℤ) : IsIso (((cochainComparison F χ).app K).app L) := by
      rw [cochainComparison_app_app]
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Compute the tensor comparison directly on a left K-flat complex whose image is K-flat.
No resolution of the second input is needed. -/
def kFlatIso (K L : CochainComplex C ℤ) [K.IsKFlat]
    [CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj K)] :
    (source F).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      (target F).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) :=
  F.mapDerivedCategory.mapIso (CochainComplex.derivedTensorKFlatLeftIso K L) ≪≫
    F.mapDerivedCategoryFactors.app (K ⊗ L) ≪≫ DerivedCategory.Q.mapIso (χ.app (K, L)) ≪≫
    (CochainComplex.derivedTensorKFlatLeftIso
      ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L)).symm ≪≫
    ((TauCeti.derivedTensor D).mapIso (F.mapDerivedCategoryFactors.app K).symm).app _ ≪≫
    ((TauCeti.derivedTensor D).obj _).mapIso (F.mapDerivedCategoryFactors.app L).symm

/-- The forward map of the K-flat comparison, expressed using the two tensor counits and
the exact-functor and cochain comparison isomorphisms. -/
@[simp]
lemma kFlatIso_hom (K L : CochainComplex C ℤ) [K.IsKFlat]
    [CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj K)] :
    (kFlatIso F χ K L).hom =
      F.mapDerivedCategory.map (CochainComplex.derivedTensorKFlatLeftIso K L).hom ≫
        F.mapDerivedCategoryFactors.hom.app (K ⊗ L) ≫ DerivedCategory.Q.map (χ.hom.app (K, L)) ≫
        (CochainComplex.derivedTensorKFlatLeftIso
          ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj L)).inv ≫
        ((TauCeti.derivedTensor D).map (F.mapDerivedCategoryFactors.inv.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (F.mapDerivedCategoryFactors.inv.app L) := (rfl)

/-- On a left K-flat complex whose image is K-flat, the inverse of `kFlatIso` is the component of
the canonical derived tensor comparison. -/
lemma kFlatIso_inv (K L : CochainComplex C ℤ) [K.IsKFlat]
    [CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj K)] :
    (kFlatIso F χ K L).inv =
      ((F.mapDerivedTensorComparison (cochainComparison F χ)).app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) := by
  rw [mapDerivedTensorComparison_app_app_of_isKFlat_left_of_isKFlat_map]
  simp [kFlatIso, Category.assoc]

end MapDerivedTensor

open MapDerivedTensor

variable (χ : uncurry.obj (MonoidalCategory.curriedTensor (CochainComplex C ℤ)) ⋙
    F.mapHomologicalComplex (.up ℤ) ≅
  (F.mapHomologicalComplex (.up ℤ)).prod (F.mapHomologicalComplex (.up ℤ)) ⋙
    uncurry.obj (MonoidalCategory.curriedTensor (CochainComplex D ℤ)))
  [IsIso (F.mapDerivedTensorComparison (cochainComparison F χ))]

private instance isIso_uncurriedComparison :
    IsIso (whiskeringLeft₂HomEquiv (F.mapDerivedTensorComparison (cochainComparison F χ)) ≫
      (uncurryObjCompIso (TauCeti.derivedTensor C) F.mapDerivedCategory).hom) := by
  have (X : DerivedCategory C × DerivedCategory C) : IsIso ((whiskeringLeft₂HomEquiv
      (F.mapDerivedTensorComparison (cochainComparison F χ)) ≫
        (uncurryObjCompIso (TauCeti.derivedTensor C) F.mapDerivedCategory).hom).app X) := by
    simp only [NatTrans.comp_app, whiskeringLeft₂HomEquiv_apply_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- An exact functor commutes with unbounded derived tensor products, naturally in both derived
inputs, when the canonical comparison of a cochain tensor isomorphism is invertible. The forward
map is the inverse of that canonical comparison on the product of the derived categories. -/
def mapDerivedTensorIso : source F ≅ target F :=
  (asIso (whiskeringLeft₂HomEquiv (F.mapDerivedTensorComparison (cochainComparison F χ)) ≫
    (uncurryObjCompIso (TauCeti.derivedTensor C) F.mapDerivedCategory).hom)).symm

/-- The inverse of `mapDerivedTensorIso` is the canonical comparison, transported to the product of
the derived categories. -/
lemma mapDerivedTensorIso_inv :
    (F.mapDerivedTensorIso χ).inv =
      whiskeringLeft₂HomEquiv (F.mapDerivedTensorComparison (cochainComparison F χ)) ≫
        (uncurryObjCompIso (TauCeti.derivedTensor C) F.mapDerivedCategory).hom := (rfl)

/-- The components of the inverse of `mapDerivedTensorIso` are those of the canonical
comparison. -/
@[simp]
lemma mapDerivedTensorIso_inv_app (X : DerivedCategory C × DerivedCategory C) :
    (F.mapDerivedTensorIso χ).inv.app X =
      ((F.mapDerivedTensorComparison (cochainComparison F χ)).app X.1).app X.2 := by
  simp [mapDerivedTensorIso_inv]

/-- When the left representative and its image are K-flat, the comparison is given by the
source and target K-flat tensor isomorphisms and the supplied cochain comparison. -/
@[simp]
lemma mapDerivedTensorIso_app_of_isKFlat (K L : CochainComplex C ℤ) [K.IsKFlat]
    [CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj K)] :
    (F.mapDerivedTensorIso χ).app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
      kFlatIso F χ K L := by
  apply Iso.ext_inv
  rw [Iso.app_inv, mapDerivedTensorIso_inv_app, kFlatIso_inv]

/-- On cochain representatives the comparison is computed by any replacement of the first input
which is K-flat before and after applying the functor, using the K-flat tensor comparison there
and transporting along the augmentation. -/
lemma mapDerivedTensorIso_app_Q {P K : CochainComplex C ℤ} (f : P ⟶ K) [QuasiIso f] [P.IsKFlat]
    [CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P)] (L : CochainComplex C ℤ) :
    let a : (DerivedCategory.Q.obj P, DerivedCategory.Q.obj L) ≅
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) :=
      (asIso (DerivedCategory.Q.map f)).prod (Iso.refl _)
    (F.mapDerivedTensorIso χ).app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
      ((source F).mapIso a).symm ≪≫ kFlatIso F χ P L ≪≫ (target F).mapIso a := by
  intro a
  rw [← mapDerivedTensorIso_app_of_isKFlat]
  exact Iso.ext (NatTrans.naturality_1 (F.mapDerivedTensorIso χ).hom a).symm

/-- A natural isomorphism is `mapDerivedTensorIso` if it is given by the K-flat tensor comparison
on some resolution of every first input which is K-flat before and after applying the functor. In
particular, an isomorphism constructed from a functorial resolution of this kind is independent of
the resolution, and its inverse is the canonical comparison. -/
lemma mapDerivedTensorIso_unique (e : source F ≅ target F)
    (he : ∀ K : CochainComplex C ℤ, ∃ (P : CochainComplex C ℤ) (f : P ⟶ K) (_ : QuasiIso f)
      (_ : P.IsKFlat) (_ : CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P)),
      ∀ L : CochainComplex C ℤ,
        e.app (DerivedCategory.Q.obj P, DerivedCategory.Q.obj L) = kFlatIso F χ P L) :
    e = F.mapDerivedTensorIso χ := by
  apply Iso.ext
  apply Localization.natTrans_ext (DerivedCategory.Q.prod DerivedCategory.Q)
    ((quasiIso C (.up ℤ)).prod (quasiIso C (.up ℤ)))
  rintro ⟨K, L⟩
  obtain ⟨P, f, _, _, _, h⟩ := he K
  let a : (DerivedCategory.Q.obj P, DerivedCategory.Q.obj L) ≅
      (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) :=
    (asIso (DerivedCategory.Q.map f)).prod (Iso.refl _)
  simp only [Functor.prod_obj]
  rw [← cancel_epi ((source F).map a.hom), e.hom.naturality a.hom,
    (F.mapDerivedTensorIso χ).hom.naturality a.hom, ← Iso.app_hom, ← Iso.app_hom, h,
    mapDerivedTensorIso_app_of_isKFlat]

end CategoryTheory.Functor
