/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.CategoryTheory.Elements.WeightedColimit.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Fubini for weighted colimits

We read the middle weight as a diagram of weights. The outer colimit is computed pointwise,
so taking a weighted colimit against the inner diagram preserves its universal property.
-/

public noncomputable section

universe u

namespace CategoryTheory.Functor.Elements

open Limits

variable {C D : Type u} [SmallCategory C] [SmallCategory D] {M : Type*} [Category* M]
  [HasColimitsOfSize.{u, u} M] (W : D ⥤ Type u) (V : Dᵒᵖ ⥤ C ⥤ Type u) (P : Cᵒᵖ ⥤ M)

/-- Taking the weighted colimit against the composite weight computes the iterated colimit. -/
def weightedFubini :
    (colimitWithWeight P).obj ((colimitWithWeight V).obj W) ≅
      (colimitWithWeight (V ⋙ colimitWithWeight P)).obj W :=
  (isColimitMapCoconeColimitWithWeight P (colimit.cocone ((π W).op ⋙ V))
    (fun c ↦ isColimitOfPreserves ((evaluation _ _).obj c) (colimit.isColimit _)))
    |>.coconePointUniqueUpToIso (colimit.isColimit _)

@[reassoc (attr := simp)]
lemma ι_weightedFubini_inv (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ V ⋙ colimitWithWeight P) a ≫ (weightedFubini W V P).inv =
      (colimitWithWeight P).map (colimit.ι ((π W).op ⋙ V) a) := by
  unfold weightedFubini
  exact IsColimit.comp_coconePointUniqueUpToIso_inv _ _ a

variable {W V P}

@[reassoc]
lemma weightedFubini_inv_naturality_weight {W' : D ⥤ Type u} (α : W ⟶ W')
    (V : Dᵒᵖ ⥤ C ⥤ Type u) (P : Cᵒᵖ ⥤ M) :
    (colimitWithWeight (V ⋙ colimitWithWeight P)).map α ≫ (weightedFubini W' V P).inv =
      (weightedFubini W V P).inv ≫ (colimitWithWeight P).map ((colimitWithWeight V).map α) := by
  apply colimit.hom_ext
  intro a
  rw [ι_colimitWithWeight_map_assoc, ι_weightedFubini_inv, ← Category.assoc, ι_weightedFubini_inv,
    ← map_comp, ι_colimitWithWeight_map]
  rfl

@[reassoc]
lemma weightedFubini_inv_naturality_middle (W : D ⥤ Type u) {V' : Dᵒᵖ ⥤ C ⥤ Type u}
    (β : V ⟶ V') (P : Cᵒᵖ ⥤ M) :
    colim.map (whiskerLeft (π W).op (whiskerRight β (colimitWithWeight P))) ≫
      (weightedFubini W V' P).inv = (weightedFubini W V P).inv ≫
        (colimitWithWeight P).map (colim.map (whiskerLeft (π W).op β)) := by
  apply colimit.hom_ext
  intro a
  rw [← Category.assoc, colimit.ι_map, Category.assoc, ι_weightedFubini_inv,
    ← Category.assoc, ι_weightedFubini_inv, ← map_comp, colimit.ι_map, map_comp]
  rfl

/-- A map of inner diagrams acts on the weighted colimits for every weight. -/
@[expose, simps]
def colimitWithWeightMap {P' : Cᵒᵖ ⥤ M} (γ : P ⟶ P') :
    colimitWithWeight.{u} P ⟶ colimitWithWeight P' where
  app U := colim.map (whiskerLeft (π U).op γ)
  naturality := by
    intro U U' f
    apply colimit.hom_ext
    intro a
    rw [ι_colimitWithWeight_map_assoc, colimit.ι_map, ← Category.assoc,
      colimit.ι_map, Category.assoc, ι_colimitWithWeight_map]
    rfl

/-- Naturality in the inner diagram, including the action of any transformation between
the two functors of weights, such as `colimitWithWeightMap`. -/
@[reassoc]
lemma weightedFubini_inv_naturality_diagram (W : D ⥤ Type u) (V : Dᵒᵖ ⥤ C ⥤ Type u)
    {P' : Cᵒᵖ ⥤ M} (γ : colimitWithWeight.{u} P ⟶ colimitWithWeight P') :
    colim.map (whiskerLeft (π W).op (whiskerLeft V γ)) ≫ (weightedFubini W V P').inv =
      (weightedFubini W V P).inv ≫ γ.app ((colimitWithWeight V).obj W) := by
  apply colimit.hom_ext
  intro a
  rw [← Category.assoc, colimit.ι_map, Category.assoc, ι_weightedFubini_inv,
    ← Category.assoc, ι_weightedFubini_inv]
  exact (γ.naturality (colimit.ι ((π W).op ⋙ V) a)).symm

end CategoryTheory.Functor.Elements
