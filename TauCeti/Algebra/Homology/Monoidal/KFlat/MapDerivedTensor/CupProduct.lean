/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.CupProduct
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal

/-!
# Exact monoidal functors preserve cup products

Let `F : C ⥤ D` be an exact monoidal functor between abelian monoidal categories with derived
tensor products, such as the inverse image of sheaves of modules along a morphism of sites. A class
`x ∈ Hⁱ(M) = Hom(𝟙, M⟦i⟧)` has an image `F^* x ∈ Hⁱ(F M)`, using the identification of `F 𝟙` with
`𝟙`. This file proves that `F^*` commutes with cup products: the canonical comparison
`F M ⊗ᴸ F N ⟶ F (M ⊗ᴸ N)` sends `F^* x ∪ F^* y` to `F^* (x ∪ y)`. The comparison need not be an
isomorphism.

The proof uses that the comparison commutes with shifts in the first variable, which on complexes is
an identity on each summand of a tensor product.

## Main declarations

* `CategoryTheory.Functor.mapDerivedTensorComparison_shiftLeft`: the comparison
  `F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)` commutes with shifts of `X`.
* `CategoryTheory.Functor.mapCohomology`: the map `Hⁱ(M) → Hⁱ(F M)`.
* `CategoryTheory.Functor.mapCohomology_derivedCup`: compatibility with cup products.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w₁ w₂

namespace CategoryTheory.Functor

section Factors

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (K : CochainComplex C ℤ) (n : ℤ)

/-- The derived functor of `F`. -/
local notation "Fᴰ" => F.mapDerivedCategory

/-- The functor on complexes induced by `F`. -/
local notation "Fᶜ" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The derived functor of `F` is computed on complexes by `F`. -/
local notation "eᴰ" => F.mapDerivedCategoryFactors

/-- The identification of the derived functor of `F` with `F` on complexes respects shifts. -/
private lemma mapDerivedCategoryFactors_shift :
    Fᴰ.map ((Q.commShiftIso n).hom.app K) ≫ (Fᴰ.commShiftIso n).hom.app (Q.obj K) ≫
        (eᴰ.hom.app K)⟦n⟧' =
      eᴰ.hom.app (K⟦n⟧) ≫ Q.map ((Fᶜ.commShiftIso n).hom.app K) ≫
        (Q.commShiftIso n).hom.app (Fᶜ.obj K) := by
  have := NatTrans.shift_app_comm eᴰ.hom n K
  simpa [Functor.commShiftIso_comp_hom_app] using this

/-- The compatibility of `eᴰ` with shifts, solved for its value at an unshifted complex. -/
private lemma shiftLeft_source :
    (Fᴰ.commShiftIso n).hom.app (Q.obj K) ≫ (eᴰ.hom.app K)⟦n⟧' ≫
      (Q.commShiftIso n).inv.app (Fᶜ.obj K) =
        Fᴰ.map ((Q.commShiftIso n).inv.app K) ≫ eᴰ.hom.app (K⟦n⟧) ≫
          Q.map ((Fᶜ.commShiftIso n).hom.app K) := by
  have := F.mapDerivedCategoryFactors_shift K n
  rw [← cancel_epi (Fᴰ.map ((Q.commShiftIso n).hom.app K)),
    ← cancel_mono ((Q.commShiftIso n).hom.app (Fᶜ.obj K))]
  simp only [Category.assoc, Iso.inv_hom_id_app, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    Functor.comp_obj, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact this

/-- The compatibility of `eᴰ` with shifts, for the inverse of `eᴰ`. -/
private lemma shiftLeft_target :
    Q.map ((Fᶜ.commShiftIso n).hom.app K) ≫ (Q.commShiftIso n).hom.app (Fᶜ.obj K) ≫
      (eᴰ.inv.app K)⟦n⟧' =
        eᴰ.inv.app (K⟦n⟧) ≫ Fᴰ.map ((Q.commShiftIso n).hom.app K) ≫
          (Fᴰ.commShiftIso n).hom.app (Q.obj K) := by
  have := F.mapDerivedCategoryFactors_shift K n
  rw [← cancel_epi (eᴰ.hom.app (K⟦n⟧)), ← reassoc_of% this, ← Functor.map_comp,
    Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
  simp

end Factors

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

omit [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- The comparison `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧` is the inclusion on the summand `K.X (p + n) ⊗ L.X q`. -/
private lemma ι_tensorShiftLeftIso_hom_f_add (K L : CochainComplex C ℤ) (n p q i : ℤ)
    (h : p + q = i) :
    ιTensorObj (K⟦n⟧) L p q i h ≫ (CochainComplex.tensorShiftLeftIso K L n).hom.f i =
      ιTensorObj K L (p + n) q (i + n) (show p + n + q = i + n by lia) :=
  (CochainComplex.ι_tensorShiftLeftIso_hom_f K L n p q i (p + n) (i + n) h rfl rfl).trans <|
    ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      (Category.comp_id _)

omit [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- On complexes, the comparison `F K ⊗ F L ≅ F (K ⊗ L)` commutes with shifts of `K`. -/
lemma tensorShiftLeftIso_hom_comp_mapCochainTensorIso (K L : CochainComplex C ℤ) (n : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K ▷
        (F.mapHomologicalComplex (.up ℤ)).obj L) ≫
      (CochainComplex.tensorShiftLeftIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n).hom ≫
        (F.mapCochainTensorIso K L).hom⟦n⟧' =
      (F.mapCochainTensorIso (K⟦n⟧) L).hom ≫
        (F.mapHomologicalComplex (.up ℤ)).map (CochainComplex.tensorShiftLeftIso K L n).hom ≫
          ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app (K ⊗ L) := by
  ext i
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  simp only [comp_f, mapCochainTensorIso_hom_f]
  refine (ι_whiskerRight_assoc _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (F.ι_mapCochainTensorXIso_hom_assoc _ _ _ _ _ _ _).symm
  rw [mapHomologicalComplex_commShiftIso_hom_app_f, mapHomologicalComplex_commShiftIso_hom_app_f]
  -- The comparison `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧` is the identity on the summand `K.X (p + n) ⊗ L.X q`,
  -- before and after applying `F`.
  have hL := ι_tensorShiftLeftIso_hom_f_add ((F.mapHomologicalComplex (.up ℤ)).obj K)
    ((F.mapHomologicalComplex (.up ℤ)).obj L) n p q i h
  have hR := (F.map_comp _ _).symm.trans
    (congrArg F.map (ι_tensorShiftLeftIso_hom_f_add K L n p q i h))
  refine ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
    (Category.id_comp _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hL)).trans ?_
  refine (congrArg (_ ≫ ·) (F.mapCochainTensorIso_hom_f K L (i + n))).trans ?_
  refine (F.ι_mapCochainTensorXIso_hom K L (p + n) q (i + n) _).trans ?_
  exact congrArg _ ((Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans hR)).symm

variable [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]
  [BraidedCategory D] [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The canonical comparison `F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)`. -/
local notation "γ" => F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom

/-- The derived functor of `F`. -/
local notation "Fᴰ" => F.mapDerivedCategory

/-- The functor on complexes induced by `F`. -/
local notation "Fᶜ" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The derived functor of `F` is computed on complexes by `F`. -/
local notation "eᴰ" => F.mapDerivedCategoryFactors

section Complexes

variable (K L : CochainComplex C ℤ) (n : ℤ)

/-- The common value on complexes of the two composites in
`CategoryTheory.Functor.mapDerivedTensorComparison_shiftLeft`. -/
private def shiftLeftModel :
    ((TauCeti.derivedTensor D).obj (Fᴰ.obj ((Q.obj K)⟦n⟧))).obj
        (Fᴰ.obj (Q.obj L)) ⟶
      (Fᴰ.obj (Q.obj (K ⊗ L)))⟦n⟧ :=
  ((TauCeti.derivedTensor D).map
      (Fᴰ.map ((Q.commShiftIso n).inv.app K))).app _ ≫
    ((TauCeti.derivedTensor D).map (eᴰ.hom.app (K⟦n⟧))).app _ ≫
      ((TauCeti.derivedTensor D).obj _).map (eᴰ.hom.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
          Q.map (F.mapCochainTensorIso (K⟦n⟧) L).hom ≫
            eᴰ.inv.app (K⟦n⟧ ⊗ L) ≫
              Fᴰ.map (Q.map (CochainComplex.tensorShiftLeftIso K L n).hom) ≫
                Fᴰ.map ((Q.commShiftIso n).hom.app (K ⊗ L)) ≫
                  (Fᴰ.commShiftIso n).hom.app (Q.obj (K ⊗ L))

private lemma shiftLeft_right_eq_model :
    (((γ).app ((Q.obj K)⟦n⟧)).app (Q.obj L) ≫
      Fᴰ.map
        (((TauCeti.derivedTensorShiftLeftIso C n).hom.app (Q.obj K)).app (Q.obj L)) ≫
      (Fᴰ.commShiftIso n).hom.app
        (((TauCeti.derivedTensor C).obj (Q.obj K)).obj (Q.obj L))) ≫
      (Fᴰ.map (((TauCeti.derivedTensorCounit C).app K).app L))⟦n⟧' =
    F.shiftLeftModel K L n := by
  have h₁ := (Fᴰ.commShiftIso n).hom.naturality
    (((TauCeti.derivedTensorCounit C).app K).app L)
  have h₂ := TauCeti.derivedTensorShiftLeftIso_hom_app_app_comp_counit K L n
  have h₃ := NatTrans.congr_app ((γ).naturality ((Q.commShiftIso n).inv.app K)) (Q.obj L)
  have h₄ := F.mapDerivedTensorComparison_fac_app_app F.mapCochainTensorCurriedIso.hom (K⟦n⟧) L
  dsimp at h₁ h₃
  rw [derivedTensorOfMapToCochain_app_app, mapCochainTensorCurriedIso_hom_app_app] at h₄
  simp only [Category.assoc]
  rw [← h₁, ← Functor.map_comp_assoc, h₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₃, reassoc_of% h₄]
  rfl

private lemma shiftLeft_left_eq_model :
    (((TauCeti.derivedTensor D).map ((Fᴰ.commShiftIso n).hom.app (Q.obj K))).app
        (Fᴰ.obj (Q.obj L)) ≫
      ((TauCeti.derivedTensorShiftLeftIso D n).hom.app (Fᴰ.obj (Q.obj K))).app
        (Fᴰ.obj (Q.obj L)) ≫
      (((γ).app (Q.obj K)).app (Q.obj L))⟦n⟧') ≫
      (Fᴰ.map (((TauCeti.derivedTensorCounit C).app K).app L))⟦n⟧' =
    F.shiftLeftModel K L n := by
  have hK := F.shiftLeft_source K n
  have hKL := F.shiftLeft_target (K ⊗ L) n
  have h₁ := F.mapDerivedTensorComparison_fac_app_app F.mapCochainTensorCurriedIso.hom K L
  rw [derivedTensorOfMapToCochain_app_app, mapCochainTensorCurriedIso_hom_app_app] at h₁
  have h₂ := NatTrans.congr_app ((TauCeti.derivedTensorShiftLeftIso D n).hom.naturality
    (eᴰ.hom.app K)) (Fᴰ.obj (Q.obj L))
  have h₃ := ((TauCeti.derivedTensorShiftLeftIso D n).hom.app (Q.obj (Fᶜ.obj K))).naturality
    (eᴰ.hom.app L)
  have h₄ := TauCeti.derivedTensorShiftLeftIso_hom_app_app_comp_counit
    (Fᶜ.obj K) (Fᶜ.obj L) n
  have h₅ := congr_arg Q.map (F.tensorShiftLeftIso_hom_comp_mapCochainTensorIso K L n)
  have h₆ := (Q.commShiftIso n).hom.naturality (F.mapCochainTensorIso K L).hom
  have h₇ := eᴰ.inv.naturality (CochainComplex.tensorShiftLeftIso K L n).hom
  have h₈ := NatTrans.congr_app ((TauCeti.derivedTensor D).congr_map hK) (Fᴰ.obj (Q.obj L))
  have h₉ := TauCeti.derivedTensorCounit_naturality ((Fᶜ.commShiftIso n).hom.app K) (𝟙 (Fᶜ.obj L))
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalCategory.tensorHom_id,
    Functor.map_comp, NatTrans.comp_app] at h₅ h₈ h₉
  dsimp at h₁ h₂ h₃ h₆ h₇
  simp only [Category.assoc]
  rw [← Functor.map_comp, h₁]
  simp only [Functor.map_comp]
  rw [← reassoc_of% h₂, ← reassoc_of% h₃, reassoc_of% h₄, ← reassoc_of% h₆,
    NatTrans.naturality_assoc, reassoc_of% h₈, ← NatTrans.naturality_assoc, reassoc_of% h₉,
    reassoc_of% h₅, hKL, reassoc_of% h₇]
  rfl

end Complexes

/-- **The derived tensor comparison commutes with shifts.** For `X` and `Y` in the derived category
of `C`, the two ways of comparing `F (X⟦n⟧) ⊗ᴸ F Y` with `F (X ⊗ᴸ Y)⟦n⟧` agree. -/
theorem mapDerivedTensorComparison_shiftLeft (X Y : DerivedCategory C) (n : ℤ) :
    ((TauCeti.derivedTensor D).map ((Fᴰ.commShiftIso n).hom.app X)).app
        (Fᴰ.obj Y) ≫
      ((TauCeti.derivedTensorShiftLeftIso D n).hom.app (Fᴰ.obj X)).app
        (Fᴰ.obj Y) ≫ (((γ).app X).app Y)⟦n⟧' =
      ((γ).app (X⟦n⟧)).app Y ≫
        Fᴰ.map (((TauCeti.derivedTensorShiftLeftIso C n).hom.app X).app Y) ≫
          (Fᴰ.commShiftIso n).hom.app
            (((TauCeti.derivedTensor C).obj X).obj Y) := by
  let F' := Fᴰ
  let S := shiftFunctor (DerivedCategory C) n
  let S' := shiftFunctor (DerivedCategory D) n
  let T := TauCeti.derivedTensor C
  let T' := TauCeti.derivedTensor D
  let τ₁ : S ⋙ F.derivedTensorOfMap ⟶ T ⋙ (whiskeringRight _ _ _).obj (F' ⋙ S') :=
    whiskerRight (F'.commShiftIso n).hom (T' ⋙ (whiskeringLeft _ _ _).obj F') ≫
      whiskerLeft F' (whiskerRight (TauCeti.derivedTensorShiftLeftIso D n).hom
        ((whiskeringLeft _ _ _).obj F')) ≫
      whiskerRight (γ) ((whiskeringRight _ _ _).obj S')
  let τ₂ : S ⋙ F.derivedTensorOfMap ⟶ T ⋙ (whiskeringRight _ _ _).obj (F' ⋙ S') :=
    whiskerLeft S (γ) ≫
      whiskerRight (TauCeti.derivedTensorShiftLeftIso C n).hom ((whiskeringRight _ _ _).obj F') ≫
      whiskerLeft T ((whiskeringRight _ _ _).map (F'.commShiftIso n).hom)
  suffices h : τ₁ = τ₂ from congr_app (congr_app h X) Y
  have := isLeftDerivedFunctor₂_comp_of_isLeftDerivedFunctor₂_tensor Q
    (Localization.inverts Q (quasiIso C (.up ℤ))) (TauCeti.derivedTensorCounit C) (F' ⋙ S')
  refine leftDerived₂_ext (LF := T ⋙ (whiskeringRight _ _ _).obj (F' ⋙ S')) (L₁ := Q) (L₂ := Q)
    (α := whiskerRight (TauCeti.derivedTensorCounit C) ((whiskeringRight _ _ _).obj (F' ⋙ S')))
    (W₁ := quasiIso C (.up ℤ)) (W₂ := quasiIso C (.up ℤ)) ?_
  ext K L
  exact (F.shiftLeft_left_eq_model K L n).trans (F.shiftLeft_right_eq_model K L n).symm

variable {M N : DerivedCategory C} {i j n : ℤ}

omit [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F] in
/-- The map `Hⁱ(M) → Hⁱ(F M)` induced by an exact monoidal functor `F`: apply `F` to a morphism
`𝟙 ⟶ M⟦i⟧`, and identify `F 𝟙` with `𝟙`. -/
def mapCohomology (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    ShiftedHom ((singleFunctor D 0).obj (𝟙_ D)) (Fᴰ.obj M) i :=
  F.mapDerivedUnitIso.hom ≫ x.map Fᴰ

/-- Tensoring with a class commutes with an exact monoidal functor. -/
lemma derivedCupLeft_mapCohomology (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i)
    (N : DerivedCategory C) :
    TauCeti.derivedCupLeft (F.mapCohomology x) (Fᴰ.obj N) ≫
      (((γ).app M).app N)⟦i⟧' =
      (TauCeti.derivedCupLeft x N).map Fᴰ := by
  have h₁ := F.mapDerivedTensorComparison_shiftLeft M N i
  have h₂ := NatTrans.congr_app ((γ).naturality x) N
  have h₃ := F.mapDerivedTensorComparison_left_unitality N
  dsimp at h₂
  rw [← cancel_epi ((TauCeti.derivedTensorLeftUnitor D).hom.app _)]
  simp only [TauCeti.derivedCupLeft_eq, mapCohomology, ShiftedHom.map, Functor.map_comp, 
    NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [h₁, reassoc_of% h₂, ← h₃]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]

/-- **Exact monoidal functors preserve cup products.** For `x ∈ Hⁱ(M)` and `y ∈ Hʲ(N)`, the
canonical comparison `F M ⊗ᴸ F N ⟶ F (M ⊗ᴸ N)` sends `F^* x ∪ F^* y` to `F^* (x ∪ y)`. -/
theorem mapCohomology_derivedCup (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) N j) (h : i + j = n) :
    TauCeti.derivedCup (F.mapCohomology x) (F.mapCohomology y) h ≫ (((γ).app M).app N)⟦n⟧' =
      F.mapCohomology (TauCeti.derivedCup x y h) := by
  have hn := (shiftFunctorAdd' (DerivedCategory D) i j n h).inv.naturality (((γ).app M).app N)
  dsimp at hn
  rw [TauCeti.derivedCup_eq_comp_derivedCupLeft, TauCeti.derivedCup_eq_comp_derivedCupLeft,
    mapCohomology.eq_def _ (y.comp _ _), ShiftedHom.map_comp, ← F.derivedCupLeft_mapCohomology,
    mapCohomology.eq_def _ y]
  simp only [ShiftedHom.comp, Category.assoc, Functor.map_comp]
  rw [hn]

end CategoryTheory.Functor
