/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian

/-!
# Transposing the cartesian nerve

Transposing all grids interchanges the two classes of morphisms and leaves their diagonals
unchanged. Since a pullback square remains a pullback after interchanging its sides, this
defines an involutive isomorphism over the nerve, natural for functors preserving pullbacks
and the two classes of arrows.
-/

open CategoryTheory Limits

universe u v w w'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}

/-- Transposing a cartesian grid exchanges its two morphism properties. -/
public lemma IsCartesianGrid.transpose {I : Type w} {J : Type w'} [Preorder I] [Preorder J]
    {F : I × J ⥤ C} (hF : IsCartesianGrid E₁ E₂ F) :
    IsCartesianGrid E₂ E₁ (CategoryTheory.Prod.swap J I ⋙ F) where
  fst_mem _ _ hi j := hF.snd_mem j hi
  snd_mem i _ _ hj := hF.fst_mem hj i
  isPullback _ _ _ _ hi hj := (hF.isPullback hj hi).flip

namespace cartesianNerve

section

variable (C E₁ E₂)

private def transposeMap : cartesianNerve C E₁ E₂ ⟶ cartesianNerve C E₂ E₁ where
  app _ := TypeCat.ofHom fun F ↦ ⟨_, F.property.transpose⟩
  naturality _ _ _ := rfl

/-- Exchange the horizontal and vertical directions of the cartesian nerve. -/
public def transpose : cartesianNerve C E₁ E₂ ≅ cartesianNerve C E₂ E₁ where
  hom := transposeMap C E₁ E₂
  inv := transposeMap C E₂ E₁
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp]
public lemma transpose_symm : (transpose C E₁ E₂).symm = transpose C E₂ E₁ :=
  (rfl)

@[reassoc (attr := simp)]
public lemma transpose_hom_transpose_hom :
    (transpose C E₁ E₂).hom ≫ (transpose C E₂ E₁).hom = 𝟙 _ :=
  (transpose C E₁ E₂).hom_inv_id

end

@[simp]
public lemma transpose_hom_app_apply_coe {n : SimplexCategoryᵒᵖ}
    (F : (cartesianNerve C E₁ E₂).obj n) :
    ((transpose C E₁ E₂).hom.app n F).val = CategoryTheory.Prod.swap _ _ ⋙ F.val :=
  (rfl)

/-- The diagonal map to the nerve is invariant under transposition. -/
@[reassoc (attr := simp)]
public lemma transpose_hom_cartesianNerveToNerve (C : Type u) [Category.{v} C]
    (E₁ E₂ : MorphismProperty C) :
    (transpose C E₁ E₂).hom ≫ cartesianNerveToNerve C E₂ E₁ = cartesianNerveToNerve C E₁ E₂ := by
  ext n F : 4
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply,
    transpose_hom_app_apply_coe,
    cartesianNerveToNerve_app_apply]
  rfl

/-- Transposing grids commutes with applying a pullback-preserving functor that carries
each class of arrows into the corresponding class in its target. -/
@[reassoc]
public lemma transpose_hom_naturality {D : Type u} [Category.{v} D]
    {E₁' E₂' : MorphismProperty D} (G : C ⥤ D) [PreservesLimitsOfShape WalkingCospan G]
    (h₁ : E₁ ≤ E₁'.inverseImage G) (h₂ : E₂ ≤ E₂'.inverseImage G) :
    (transpose C E₁ E₂).hom ≫ cartesianNerveMap G h₂ h₁ =
      cartesianNerveMap G h₁ h₂ ≫ (transpose D E₁' E₂').hom := by
  ext n F : 4
  apply Subtype.ext
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply,
    cartesianNerveMap_app_apply_coe,
    transpose_hom_app_apply_coe]
  rfl

end cartesianNerve

end TauCeti
