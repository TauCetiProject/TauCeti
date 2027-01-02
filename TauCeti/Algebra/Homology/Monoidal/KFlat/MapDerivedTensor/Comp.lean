/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal

/-!
# Derived tensor comparisons of a composite functor

Let `F : C ⥤ D` and `G : D ⥤ E` be exact monoidal functors between abelian monoidal categories with
derived tensor products, which also preserve the coproducts that form total tensor complexes (for
example left adjoints, such as inverse images of sheaves). Each has a comparison
`F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)` of derived tensor products. This file proves that the comparison of
`F ⋙ G` is the comparison of `G` followed by the image under `G` of the comparison of `F`. More
generally, let `H` be a third such functor and `e : F ⋙ G ⟶ H` a monoidal natural transformation.
Then the induced transformation of derived functors carries this composite to the comparison of `H`.
For inverse images of sheaves of modules, `e` is the isomorphism `f⁻¹ g⁻¹ ≅ (g ∘ f)⁻¹`.

The statement is proved for left derived functors `LF`, `LG` and `LH` of functors which need not be
exact, with any natural maps of complexes `F K ⊗ F L ⟶ F (K ⊗ L)`, and for a natural transformation
`LF ⋙ LG ⟶ LH` lying over a transformation of functors on complexes. No preservation of K-flat
complexes is needed.

## Main results

* `CategoryTheory.Functor.leftDerivedTensorComparison_comp`: the composition law for
  `CategoryTheory.Functor.leftDerivedTensorComparison`.
* `CategoryTheory.Functor.mapDerivedTensorComparison_comp`: the composition law for exact monoidal
  functors which preserve the coproducts that form total tensor complexes.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w₁ w₂ w₃

namespace CategoryTheory.Functor

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory C] [HasDerivedCategory.{w₁} C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w₂} D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  {E : Type*} [Category* E] [Abelian E] [MonoidalCategory E] [MonoidalPreadditive E]
  [∀ X Y : GradedObject ℤ E, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ E, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory E] [HasDerivedCategory.{w₃} E]
  [(CochainComplex.KFlat.localizerMorphism E).IsLeftDerivabilityStructure]

/-- The derived tensor product of two composites is the composite of two derived tensor products. -/
private lemma derivedTensor_map_comp_app_comp_map_comp {A₁ A₂ A₃ B₁ B₂ B₃ : DerivedCategory E}
    (f : A₁ ⟶ A₂) (f' : A₂ ⟶ A₃) (g : B₁ ⟶ B₂) (g' : B₂ ⟶ B₃) :
    ((TauCeti.derivedTensor E).map (f ≫ f')).app B₁ ≫
        ((TauCeti.derivedTensor E).obj A₃).map (g ≫ g') =
      (((TauCeti.derivedTensor E).map f).app B₁ ≫ ((TauCeti.derivedTensor E).obj A₂).map g) ≫
        ((TauCeti.derivedTensor E).map f').app B₂ ≫ ((TauCeti.derivedTensor E).obj A₃).map g' := by
  simp

section LeftDerived

variable (LF : DerivedCategory C ⥤ DerivedCategory D) {F : C ⥤ D} [F.Additive]
  (α : DerivedCategory.Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (χF : (((whiskeringLeft₂ (CochainComplex D ℤ)).obj (F.mapHomologicalComplex (.up ℤ))).obj
      (F.mapHomologicalComplex (.up ℤ))).obj
        (MonoidalCategory.curriedTensor (CochainComplex D ℤ)) ⟶
    MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
      (whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ)))
  (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P))
  (LG : DerivedCategory D ⥤ DerivedCategory E) {G : D ⥤ E} [G.Additive]
  (β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (χG : (((whiskeringLeft₂ (CochainComplex E ℤ)).obj (G.mapHomologicalComplex (.up ℤ))).obj
      (G.mapHomologicalComplex (.up ℤ))).obj
        (MonoidalCategory.curriedTensor (CochainComplex E ℤ)) ⟶
    MonoidalCategory.curriedTensor (CochainComplex D ℤ) ⋙
      (whiskeringRight _ _ _).obj (G.mapHomologicalComplex (.up ℤ)))
  (hβ : ∀ (P : CochainComplex D ℤ) [P.IsKFlat], IsIso (β.app P))
  (LH : DerivedCategory C ⥤ DerivedCategory E) {H : C ⥤ E} [H.Additive]
  (γ : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (χH : (((whiskeringLeft₂ (CochainComplex E ℤ)).obj (H.mapHomologicalComplex (.up ℤ))).obj
      (H.mapHomologicalComplex (.up ℤ))).obj
        (MonoidalCategory.curriedTensor (CochainComplex E ℤ)) ⟶
    MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
      (whiskeringRight _ _ _).obj (H.mapHomologicalComplex (.up ℤ)))
  (hγ : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (γ.app P))

/-- **Derived tensor comparisons compose.** Let `LF`, `LG` and `LH` be left derived functors of `F`,
`G` and `H`, computed on K-flat complexes, with maps `χF`, `χG` and `χH` of complexes as in
`leftDerivedTensorComparison`. If `e : F ⋙ G ⟶ H` on complexes is compatible with these maps on
K-flat complexes, then every `τ : LF ⋙ LG ⟶ LH` lying over `e` on K-flat complexes is compatible
with the derived comparisons: the composite
`LG (LF X) ⊗ᴸ LG (LF Y) ⟶ LG (LF X ⊗ᴸ LF Y) ⟶ LG (LF (X ⊗ᴸ Y)) ⟶ LH (X ⊗ᴸ Y)` is `τ ⊗ᴸ τ` followed
by the comparison of `LH`. -/
theorem leftDerivedTensorComparison_comp
    (e : F.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ) ⟶
      H.mapHomologicalComplex (.up ℤ))
    (he : ∀ (K L : CochainComplex C ℤ) [K.IsKFlat] [L.IsKFlat],
      (χG.app ((F.mapHomologicalComplex (.up ℤ)).obj K)).app
          ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        (G.mapHomologicalComplex (.up ℤ)).map ((χF.app K).app L) ≫ e.app (K ⊗ L) =
      (e.app K ⊗ₘ e.app L) ≫ (χH.app K).app L)
    (τ : LF ⋙ LG ⟶ LH)
    (hτ : ∀ (K : CochainComplex C ℤ) [K.IsKFlat], τ.app (DerivedCategory.Q.obj K) ≫ γ.app K =
      LG.map (α.app K) ≫ β.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map (e.app K))
    (X Y : DerivedCategory C) :
    ((LG.leftDerivedTensorComparison β χG hβ).app (LF.obj X)).app (LF.obj Y) ≫
        LG.map (((LF.leftDerivedTensorComparison α χF hα).app X).app Y) ≫ τ.app _ =
      ((TauCeti.derivedTensor E).map (τ.app X)).app _ ≫
        ((TauCeti.derivedTensor E).obj _).map (τ.app Y) ≫
          ((LH.leftDerivedTensorComparison γ χH hγ).app X).app Y := by
  let W := whiskeringLeft₂ (C₁ := DerivedCategory C) (C₂ := DerivedCategory C)
    (D₁ := DerivedCategory E) (D₂ := DerivedCategory E) (DerivedCategory E)
  let W' := whiskeringLeft₂ (C₁ := DerivedCategory C) (C₂ := DerivedCategory C)
    (D₁ := DerivedCategory D) (D₂ := DerivedCategory D) (DerivedCategory E)
  let τ₁ : ((W.obj (LF ⋙ LG)).obj (LF ⋙ LG)).obj (TauCeti.derivedTensor E) ⟶
      TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LH :=
    ((W'.obj LF).obj LF).map (LG.leftDerivedTensorComparison β χG hβ) ≫
      whiskerRight (LF.leftDerivedTensorComparison α χF hα) ((whiskeringRight _ _ _).obj LG) ≫
        whiskerLeft (TauCeti.derivedTensor C) ((whiskeringRight _ _ _).map τ)
  let τ₂ : ((W.obj (LF ⋙ LG)).obj (LF ⋙ LG)).obj (TauCeti.derivedTensor E) ⟶
      TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LH :=
    ((W.map τ).app (LF ⋙ LG)).app (TauCeti.derivedTensor E) ≫
      ((W.obj LH).map τ).app (TauCeti.derivedTensor E) ≫ LH.leftDerivedTensorComparison γ χH hγ
  suffices h : τ₁ = τ₂ by
    simpa [τ₁, τ₂, W, W'] using NatTrans.congr_app (NatTrans.congr_app h X) Y
  refine DerivedCategory.natTrans₂_ext_of_isKFlat fun P R _ _ ↦ ?_
  have := hγ (P ⊗ R)
  have hF := LF.leftDerivedTensorComparison_fac_app_app α χF hα P R
  have hG := LG.leftDerivedTensorComparison_fac_app_app β χG hβ
    ((F.mapHomologicalComplex (.up ℤ)).obj P) ((F.mapHomologicalComplex (.up ℤ)).obj R)
  have hH := LH.leftDerivedTensorComparison_fac_app_app γ χH hγ P R
  have hcF := τ.naturality (((TauCeti.derivedTensorCounit C).app P).app R)
  have hβF := β.naturality ((χF.app P).app R)
  -- Naturality of the comparison of `LG` in both variables.
  have h₁ := NatTrans.congr_app ((LG.leftDerivedTensorComparison β χG hβ).naturality (α.app P))
    (LF.obj (DerivedCategory.Q.obj R))
  have h₂ := ((LG.leftDerivedTensorComparison β χG hβ).app
    (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P))).naturality (α.app R)
  have hc := TauCeti.derivedTensorCounit_naturality (e.app P) (e.app R)
  dsimp at hF hG hH hcF hβF h₁ h₂ hc
  rw [← cancel_mono (LH.map (((TauCeti.derivedTensorCounit C).app P).app R) ≫ γ.app (P ⊗ R))]
  dsimp [τ₁, τ₂, W, W']
  simp only [Category.assoc]
  -- Both sides are the composite through `G F P ⊗ᴸ G F R ⟶ H P ⊗ᴸ H R ⟶ H P ⊗ H R ⟶ H (P ⊗ R)`.
  rw [hH, ← reassoc_of% hcF, hτ, ← LG.map_comp_assoc, ← LG.map_comp_assoc, Category.assoc, hF]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hβF, ← reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% hG]
  simp only [← Functor.map_comp, he]
  have hT := derivedTensor_map_comp_app_comp_map_comp (τ.app (DerivedCategory.Q.obj P)) (γ.app P)
    (τ.app (DerivedCategory.Q.obj R)) (γ.app R)
  rw [hτ, hτ, derivedTensor_map_comp_app_comp_map_comp,
    derivedTensor_map_comp_app_comp_map_comp] at hT
  simp only [Category.assoc] at hT
  rw [← reassoc_of% hT, Functor.map_comp, reassoc_of% hc]

end LeftDerived

section Exact

variable (F : C ⥤ D) (G : D ⥤ E) {H : C ⥤ E}
  [F.Additive] [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [G.Additive] [G.Monoidal] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) G]
  [H.Additive] [H.Monoidal] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) H]

/-- **The derived tensor comparisons of exact monoidal functors compose.** Let `F`, `G` and `H` be
exact monoidal functors, each of which also preserves the coproducts that form total tensor
complexes. For a monoidal natural transformation `e : F ⋙ G ⟶ H`, the induced transformation
`G (F X) ⟶ H X` of derived functors carries the composite
`G (F X) ⊗ᴸ G (F Y) ⟶ G (F X ⊗ᴸ F Y) ⟶ G (F (X ⊗ᴸ Y))` of the comparisons of `G` and `F` to the
comparison of `H`. -/
@[reassoc]
theorem mapDerivedTensorComparison_comp (e : F ⋙ G ⟶ H) [NatTrans.IsMonoidal e]
    (X Y : DerivedCategory C) :
    ((G.mapDerivedTensorComparison G.mapCochainTensorCurriedIso.hom).app
          (F.mapDerivedCategory.obj X)).app (F.mapDerivedCategory.obj Y) ≫
        G.mapDerivedCategory.map
          (((F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom).app X).app Y) ≫
        ((mapDerivedCategoryCompIso F G).hom ≫ NatTrans.mapDerivedCategory e).app _ =
      ((TauCeti.derivedTensor E).map
          (((mapDerivedCategoryCompIso F G).hom ≫ NatTrans.mapDerivedCategory e).app X)).app _ ≫
        ((TauCeti.derivedTensor E).obj _).map
          (((mapDerivedCategoryCompIso F G).hom ≫ NatTrans.mapDerivedCategory e).app Y) ≫
        ((H.mapDerivedTensorComparison H.mapCochainTensorCurriedIso.hom).app X).app Y := by
  simp only [mapDerivedTensorComparison_eq_leftDerivedTensorComparison]
  let e' := (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom ≫
    NatTrans.mapHomologicalComplex e (.up ℤ)
  have : NatTrans.IsMonoidal (Iso.refl (F ⋙ G)).hom := inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  refine leftDerivedTensorComparison_comp F.mapDerivedCategory F.mapDerivedCategoryFactors.hom
    F.mapCochainTensorCurriedIso.hom (fun _ _ ↦ inferInstance) G.mapDerivedCategory
    G.mapDerivedCategoryFactors.hom G.mapCochainTensorCurriedIso.hom (fun _ _ ↦ inferInstance)
    H.mapDerivedCategory H.mapDerivedCategoryFactors.hom H.mapCochainTensorCurriedIso.hom
    (fun _ _ ↦ inferInstance) e' (fun K L _ _ ↦ ?_) _ (fun K _ ↦ ?_) X Y
  · have h := NatTrans.IsMonoidal.tensor (τ := e') K L
    simpa using h
  · rw [NatTrans.comp_app, mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    -- Both transformations of complexes have the components of `e` in each degree.
    have h : e'.app K = (NatTrans.mapHomologicalComplex e (.up ℤ)).app K := by ext; simp [e']
    rw [Category.comp_id, h]

end Exact

end CategoryTheory.Functor
