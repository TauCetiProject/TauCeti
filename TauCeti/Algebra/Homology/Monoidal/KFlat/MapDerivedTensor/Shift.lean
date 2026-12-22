/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor.Shift
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Shift

/-!
# The derived tensor comparison of an exact monoidal functor commutes with shifts

Let `F : C ⥤ D` be an exact monoidal functor between abelian monoidal categories with derived
tensor products, which preserves the coproducts defining total tensor complexes. This file proves
that the canonical comparison `F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)` commutes with the isomorphisms
`X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧` of `TauCeti.derivedTensorShiftLeftIso` and the commutation of the
derived functor of `F` with shifts. On complexes, both composites are computed by the
comparison `F K ⊗ F L ≅ F (K ⊗ L)`, which commutes with shifts of `K`
(`CategoryTheory.Functor.mapBifunctorShift₁Iso_hom_comp_mapCochainTensorIso`).

## Main declarations

* `CategoryTheory.Functor.mapDerivedTensorComparison_shiftLeft`: the comparison
  `F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)` commutes with shifts of `X`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w₁ w₂

namespace CategoryTheory.Functor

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
              Fᴰ.map (Q.map (CochainComplex.mapBifunctorShift₁Iso K L
                (MonoidalCategory.curriedTensor C) n).hom) ≫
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
  dsimp only [shiftLeftModel, Functor.comp_obj]
  have h₁ := (Fᴰ.commShiftIso n).hom.naturality
    (((TauCeti.derivedTensorCounit C).app K).app L)
  have h₂ := TauCeti.derivedTensorShiftLeftIso_hom_app_app_comp_counit K L n
  have h₃ := NatTrans.congr_app ((γ).naturality ((Q.commShiftIso n).inv.app K)) (Q.obj L)
  have h₄ := F.mapDerivedTensorComparison_fac_app_app F.mapCochainTensorCurriedIso.hom (K⟦n⟧) L
  rw [derivedTensorOfMapToCochain_app_app, mapCochainTensorCurriedIso_hom_app_app] at h₄
  dsimp at h₁ h₃ h₄
  simp only [Category.assoc]
  rw [← h₁, ← Functor.map_comp_assoc, h₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₃, reassoc_of% h₄]

private lemma shiftLeft_left_eq_model :
    (((TauCeti.derivedTensor D).map ((Fᴰ.commShiftIso n).hom.app (Q.obj K))).app
        (Fᴰ.obj (Q.obj L)) ≫
      ((TauCeti.derivedTensorShiftLeftIso D n).hom.app (Fᴰ.obj (Q.obj K))).app
        (Fᴰ.obj (Q.obj L)) ≫
      (((γ).app (Q.obj K)).app (Q.obj L))⟦n⟧') ≫
      (Fᴰ.map (((TauCeti.derivedTensorCounit C).app K).app L))⟦n⟧' =
    F.shiftLeftModel K L n := by
  dsimp only [shiftLeftModel, Functor.comp_obj]
  -- The compatibility of `eᴰ` with shifts, solved for its value at the unshifted complex `K`.
  have hK : (Fᴰ.commShiftIso n).hom.app (Q.obj K) ≫ (eᴰ.hom.app K)⟦n⟧' ≫
      (Q.commShiftIso n).inv.app (Fᶜ.obj K) =
        Fᴰ.map ((Q.commShiftIso n).inv.app K) ≫ eᴰ.hom.app (K⟦n⟧) ≫
          Q.map ((Fᶜ.commShiftIso n).hom.app K) := by
    rw [← cancel_epi (Fᴰ.map ((Q.commShiftIso n).hom.app K)),
      ← cancel_mono ((Q.commShiftIso n).hom.app (Fᶜ.obj K))]
    simpa [← Functor.map_comp_assoc] using F.mapDerivedCategoryFactors_hom_app_shift K n
  have hKL := F.mapDerivedCategoryFactors_inv_app_shift (K ⊗ L) n
  have h₁ := F.mapDerivedTensorComparison_fac_app_app F.mapCochainTensorCurriedIso.hom K L
  rw [derivedTensorOfMapToCochain_app_app, mapCochainTensorCurriedIso_hom_app_app] at h₁
  have h₂ := NatTrans.congr_app ((TauCeti.derivedTensorShiftLeftIso D n).hom.naturality
    (eᴰ.hom.app K)) (Fᴰ.obj (Q.obj L))
  have h₃ := ((TauCeti.derivedTensorShiftLeftIso D n).hom.app (Q.obj (Fᶜ.obj K))).naturality
    (eᴰ.hom.app L)
  have h₄ := TauCeti.derivedTensorShiftLeftIso_hom_app_app_comp_counit
    (Fᶜ.obj K) (Fᶜ.obj L) n
  have h₅ := congr_arg Q.map (F.mapBifunctorShift₁Iso_hom_comp_mapCochainTensorIso K L n)
  have h₆ := (Q.commShiftIso n).hom.naturality (F.mapCochainTensorIso K L).hom
  -- The naturality of `eᴰ.inv`, with the total complex written as `K ⊗ L`.
  have h₇ : Q.map (Fᶜ.map (CochainComplex.mapBifunctorShift₁Iso K L
        (MonoidalCategory.curriedTensor C) n).hom) ≫ eᴰ.inv.app ((K ⊗ L)⟦n⟧) =
      eᴰ.inv.app (K⟦n⟧ ⊗ L) ≫ Fᴰ.map (Q.map (CochainComplex.mapBifunctorShift₁Iso K L
        (MonoidalCategory.curriedTensor C) n).hom) :=
    eᴰ.inv.naturality _
  have h₈ := NatTrans.congr_app ((TauCeti.derivedTensor D).congr_map hK) (Fᴰ.obj (Q.obj L))
  have h₉ := TauCeti.derivedTensorCounit_naturality ((Fᶜ.commShiftIso n).hom.app K) (𝟙 (Fᶜ.obj L))
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalCategory.tensorHom_id,
    Functor.map_comp, NatTrans.comp_app] at h₅ h₈ h₉
  dsimp at h₁ h₂ h₃ h₆
  simp only [Category.assoc]
  rw [← Functor.map_comp, h₁]
  simp only [Functor.map_comp]
  rw [← reassoc_of% h₂, ← reassoc_of% h₃, reassoc_of% h₄, ← reassoc_of% h₆,
    NatTrans.naturality_assoc, reassoc_of% h₈, ← NatTrans.naturality_assoc, reassoc_of% h₉,
    reassoc_of% h₅, hKL, reassoc_of% h₇]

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

end CategoryTheory.Functor
