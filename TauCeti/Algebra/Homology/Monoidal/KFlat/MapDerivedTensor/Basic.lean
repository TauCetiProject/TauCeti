/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.LeftDerived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The canonical comparison for an exact functor and derived tensor

An exact additive functor equipped with a comparison for unbounded cochain tensor products
has a canonical morphism from the derived tensor of its images to the image of the derived
tensor. It is the comparison `Functor.leftDerivedTensorComparison` for functors that are only left
derived, applied to the derived functor of the exact functor. The supplied cochain comparison has components
`F(K) ⊗ F(L) ⟶ F(K ⊗ L)` and need not be invertible.

For the derived comparison to be invertible, it suffices to choose, for each left input, a
quasi-isomorphic replacement `P` such that `F(P)` is K-flat and the component map
`F(P) ⊗ F(L) ⟶ F(P ⊗ L)` is a quasi-isomorphism for every K-flat second input `L`. The complex
`P` itself need not be K-flat.

## References

* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX).
* Adapted from the retained canonical comparison in
  [Tau Ceti PR #47483](https://github.com/TauCetiProject/TauCeti/pull/47483).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w₁ w₂

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]

namespace CategoryTheory.Functor

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Apply the exact derived functor after tensoring. -/
abbrev mapDerivedTensor :=
  TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj F.mapDerivedCategory

/-- Tensor the two images under the exact derived functor. -/
abbrev derivedTensorOfMap :=
  (((whiskeringLeft₂ (DerivedCategory D)).obj F.mapDerivedCategory).obj
    F.mapDerivedCategory).obj (TauCeti.derivedTensor D)

variable (χ :
  (((whiskeringLeft₂ (CochainComplex D ℤ)).obj (F.mapHomologicalComplex (.up ℤ))).obj
    (F.mapHomologicalComplex (.up ℤ))).obj
      (MonoidalCategory.curriedTensor (CochainComplex D ℤ)) ⟶
  MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
    (whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ)))

/-- The canonical comparison from the derived tensor of the images to the image of the
unbounded derived tensor. The cochain map `χ` has components
`F(K) ⊗ F(L) ⟶ F(K ⊗ L)` and need not be invertible. No compatible K-flat
replacement is needed to define the comparison. -/
def mapDerivedTensorComparison : derivedTensorOfMap F ⟶ mapDerivedTensor F :=
  F.mapDerivedCategory.leftDerivedTensorComparison F.mapDerivedCategoryFactors.hom χ fun _ _ ↦ inferInstance

/-- The comparison for an exact functor is the comparison `leftDerivedTensorComparison` for its
derived functor. -/
lemma mapDerivedTensorComparison_eq_leftDerivedTensorComparison :
    F.mapDerivedTensorComparison χ =
      F.mapDerivedCategory.leftDerivedTensorComparison F.mapDerivedCategoryFactors.hom χ fun _ _ ↦ inferInstance :=
  (rfl)

/-- On localized complexes, the canonical comparison followed by the image of the source tensor
counit is the target tensor counit, transported along the cochain map `χ`. -/
@[reassoc (attr := simp)]
lemma mapDerivedTensorComparison_fac_app_app (K L : CochainComplex C ℤ) :
    ((F.mapDerivedTensorComparison χ).app (DerivedCategory.Q.obj K)).app
      (DerivedCategory.Q.obj L) ≫ F.mapDerivedCategory.map
        (((TauCeti.derivedTensorCounit C).app K).app L) =
      ((TauCeti.derivedTensor D).map (F.mapDerivedCategoryFactors.hom.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (F.mapDerivedCategoryFactors.hom.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
        DerivedCategory.Q.map ((χ.app K).app L) ≫
        F.mapDerivedCategoryFactors.inv.app (K ⊗ L) := by
  rw [← cancel_mono (F.mapDerivedCategoryFactors.hom.app (K ⊗ L))]
  simp [mapDerivedTensorComparison_eq_leftDerivedTensorComparison]

/-- The counit equation uniquely determines the canonical comparison. -/
lemma mapDerivedTensorComparison_unique (γ : derivedTensorOfMap F ⟶ mapDerivedTensor F)
    (hγ : ∀ K L : CochainComplex C ℤ,
      (γ.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        F.mapDerivedCategory.map (((TauCeti.derivedTensorCounit C).app K).app L) =
      ((TauCeti.derivedTensor D).map (F.mapDerivedCategoryFactors.hom.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (F.mapDerivedCategoryFactors.hom.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
        DerivedCategory.Q.map ((χ.app K).app L) ≫
        F.mapDerivedCategoryFactors.inv.app (K ⊗ L)) :
    γ = F.mapDerivedTensorComparison χ :=
  F.mapDerivedCategory.leftDerivedTensorComparison_unique _ _ _ γ fun K L _ _ ↦ by
    simp [reassoc_of% hγ K L]

/-- Where the image under `F.mapDerivedCategory` of the source tensor counit is invertible, the
comparison is the supplied map to the cochain tensor followed by the inverse of that image. This
holds in particular when the source tensor counit itself is invertible. -/
lemma mapDerivedTensorComparison_app_app_of_isIso_map_derivedTensorCounit
    (K L : CochainComplex C ℤ)
    [IsIso (F.mapDerivedCategory.map (((TauCeti.derivedTensorCounit C).app K).app L))] :
    ((F.mapDerivedTensorComparison χ).app (DerivedCategory.Q.obj K)).app
      (DerivedCategory.Q.obj L) =
      (((TauCeti.derivedTensor D).map (F.mapDerivedCategoryFactors.hom.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (F.mapDerivedCategoryFactors.hom.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
        DerivedCategory.Q.map ((χ.app K).app L) ≫
        F.mapDerivedCategoryFactors.inv.app (K ⊗ L)) ≫
        CategoryTheory.inv (F.mapDerivedCategory.map
          (((TauCeti.derivedTensorCounit C).app K).app L)) := by
  rw [IsIso.eq_comp_inv, mapDerivedTensorComparison_fac_app_app]

/-- On a K-flat left model whose image is K-flat, the comparison is the composite of
ordinary cochain compatibility with the two K-flat tensor computation isomorphisms. -/
@[simp]
lemma mapDerivedTensorComparison_app_app_of_isKFlat_left_of_isKFlat_map
    (K L : CochainComplex C ℤ) [K.IsKFlat]
    [CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj K)] :
    ((F.mapDerivedTensorComparison χ).app (DerivedCategory.Q.obj K)).app
      (DerivedCategory.Q.obj L) =
      (((TauCeti.derivedTensor D).mapIso (F.mapDerivedCategoryFactors.app K)).app _).hom ≫
        (((TauCeti.derivedTensor D).obj _).mapIso (F.mapDerivedCategoryFactors.app L)).hom ≫
        (CochainComplex.derivedTensorKFlatLeftIso
          ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj L)).hom ≫
        DerivedCategory.Q.map ((χ.app K).app L) ≫
        F.mapDerivedCategoryFactors.inv.app (K ⊗ L) ≫
        (F.mapDerivedCategory.mapIso (CochainComplex.derivedTensorKFlatLeftIso K L)).inv := by
  rw [mapDerivedTensorComparison_app_app_of_isIso_map_derivedTensorCounit]
  simp [Category.assoc]

/-- If the component map of `χ` is a quasi-isomorphism, the image under `F.mapDerivedCategory`
of the source tensor counit is invertible and the target tensor counit is invertible, then the
canonical component is invertible. The counit instances for K-flat complexes supply the last two
hypotheses when either factor is K-flat before applying `F` and either factor, possibly the other
one, is K-flat after applying `F`. -/
instance isIso_mapDerivedTensorComparison_app_app
    (K L : CochainComplex C ℤ) [QuasiIso ((χ.app K).app L)]
    [IsIso (F.mapDerivedCategory.map (((TauCeti.derivedTensorCounit C).app K).app L))]
    [IsIso (((TauCeti.derivedTensorCounit D).app
      ((F.mapHomologicalComplex (.up ℤ)).obj K)).app
        ((F.mapHomologicalComplex (.up ℤ)).obj L))] :
    IsIso (((F.mapDerivedTensorComparison χ).app (DerivedCategory.Q.obj K)).app
      (DerivedCategory.Q.obj L)) := by
  rw [mapDerivedTensorComparison_app_app_of_isIso_map_derivedTensorCounit]
  infer_instance

/-- Suppose every left input has a replacement whose image under `F` is K-flat, and for which the
component map of `χ` is a quasi-isomorphism for every K-flat second input. Then the derived
comparison is an isomorphism. The replacements need neither be functorial nor K-flat before
applying `F`, and the images of the second inputs need not be K-flat. -/
theorem isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map
    (h : ∀ K : CochainComplex C ℤ, ∃ (P : CochainComplex C ℤ) (f : P ⟶ K),
      QuasiIso f ∧
        CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P) ∧
        ∀ L : CochainComplex C ℤ, L.IsKFlat → QuasiIso ((χ.app P).app L)) :
    IsIso (F.mapDerivedTensorComparison χ) := by
  let Φ := CochainComplex.KFlat.localizerMorphism C
  rw [Φ.isIso_iff_of_hasLeftResolutions DerivedCategory.Q]
  intro K
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  obtain ⟨P, f, hf, hFP, hχ⟩ := h K.obj
  -- Transport the first variable along the chosen replacement `f : P ⟶ K.obj`.
  refine (NatTrans.isIso_app_iff_of_iso (F.mapDerivedTensorComparison χ)
    (asIso (DerivedCategory.Q.map f))).1 ?_
  rw [Φ.isIso_iff_of_hasLeftResolutions DerivedCategory.Q]
  intro L
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  have := hχ L.obj ((CochainComplex.kFlat_iff L.obj).1 L.property)
  exact isIso_mapDerivedTensorComparison_app_app F χ P L.obj

end CategoryTheory.Functor
