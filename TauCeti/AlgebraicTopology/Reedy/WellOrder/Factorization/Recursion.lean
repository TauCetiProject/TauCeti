/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Recursion

import TauCeti.CategoryTheory.NatTrans

/-!
# Transfinite recursion for factorizations on a well-order

One-step factorizations recover their old objects exactly below the new stage. This gives
successor and limit recovery equations for Mathlib's `WellOrderInductionData`, hence a
compatible family of factorizations on every closed initial interval.
The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder.FactorizationOn

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {j : J} {I J' : MorphismProperty C}

private lemma restrict_extend_mid (d : Factorisation (subsetMap φ (Set.Iio j)))
    [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C]
    (hf : MapFactorizationData I J' (corner d)) {i : J} (hi : i < j) :
    (Factorisation.whiskerLeft (Set.initialSegIicIicOfLE hi.le).monotone.functor
      (FactorizationOn.extend d hf)).mid =
      (Factorisation.whiskerLeft (iicToIio hi).monotone.functor d).mid := by
  apply Arrow.functor_ext
  intro a b f
  -- Rewrite the restricted appended functor on arrows using its cocone presentation.
  change arrowMap (ofCocone (newCocone d hf)) a.val b.val (leOfHom f)
      (b.property.trans hi.le) =
    Arrow.mk (d.mid.map (homOfLE (leOfHom f) :
      (⟨a.val, lt_of_le_of_lt a.property hi⟩ : Set.Iio j) ⟶
        ⟨b.val, lt_of_le_of_lt b.property hi⟩))
  rw [arrowMap_ofCocone]

private lemma restrict_extend (d : Factorisation (subsetMap φ (Set.Iio j)))
    [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C]
    (hf : MapFactorizationData I J' (corner d)) {i : J} (hi : i < j) :
    Factorisation.whiskerLeft (Set.initialSegIicIicOfLE hi.le).monotone.functor
      (FactorizationOn.extend d hf) =
      Factorisation.whiskerLeft (iicToIio hi).monotone.functor d := by
  have hmid := restrict_extend_mid d hf hi
  apply Factorisation.ext hmid
  -- The source functors are definitionally equal; compare their components heterogeneously.
  · refine NatTrans.heq_of_heq_app rfl hmid _ _ ?_
    intro a
    -- Compute the first components of the two restrictions and of `extend`.
    change (extendI d hf).app ⟨a.val, a.property.trans hi.le⟩ ≍
      d.ι.app ⟨a.val, lt_of_le_of_lt a.property hi⟩
    rw [extendI_app_of_lt d hf a.val (lt_of_le_of_lt a.property hi)]
    exact comp_eqToHom_heq (d.ι.app ⟨a.val, lt_of_le_of_lt a.property hi⟩)
      (ofCocone_obj_eq (newCocone d hf) a.val (lt_of_le_of_lt a.property hi)).symm
  -- The target functors are definitionally equal; compare their components heterogeneously.
  · refine NatTrans.heq_of_heq_app hmid rfl _ _ ?_
    intro a
    -- Compute the second components of the two restrictions and of `extend`.
    change (extendP d hf).app ⟨a.val, a.property.trans hi.le⟩ ≍
      d.π.app ⟨a.val, lt_of_le_of_lt a.property hi⟩
    rw [extendP_app_of_lt d hf a.val (lt_of_le_of_lt a.property hi)]
    exact eqToHom_comp_heq (d.π.app ⟨a.val, lt_of_le_of_lt a.property hi⟩)
      (ofCocone_obj_eq (newCocone d hf) a.val (lt_of_le_of_lt a.property hi))

/-- The empty factorization below the least stage. -/
def empty [OrderBot J] : Factorisation (subsetMap φ (Set.Iio (⊥ : J))) where
  mid :=
    { obj := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      map := fun {i} ↦ (not_lt_bot i.property).elim
      map_id := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      map_comp := fun {i} ↦ (not_lt_bot i.property).elim }
  ι := natTransIioBot
  π := natTransIioBot
  ι_π := by
    apply NatTrans.ext
    funext ⟨i, hi⟩
    exact (not_lt_bot hi).elim

/-- The previous section determined by a factorization at a successor's predecessor. -/
abbrev closedSection [SuccOrder J] {j : J} (hj : ¬IsMax j)
    (d : Factorisation (subsetMap φ (Set.Iic j))) :
    ((Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op ⋙
      factorizationPresheaf φ).sections where
  val := fun ⟨i, hi⟩ ↦ Factorisation.whiskerLeft (Set.initialSegIicIicOfLE
    ((Order.lt_succ_iff_of_not_isMax hj).1 hi)).monotone.functor d
  property := by
    intro i₁ i₂ f
    apply Factorisation.ext <;> cat_disch

/-- The base factorization at the least stage. -/
-- Assembly’s base-stage equation unfolds this chosen factorization.
@[expose]
noncomputable def initial [OrderBot J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : Factorisation (subsetMap φ (Set.Iic (⊥ : J))) :=
  FactorizationOn.extend empty (factorizationData I J' (corner (empty (φ := φ))))

/-- Successor and limit data for constructing a factorization by transfinite recursion. -/
-- Assembly’s successor and limit equations unfold this recursion data.
@[expose]
noncomputable def inductionData [SuccOrder J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :
    (factorizationPresheaf φ).WellOrderInductionData where
  succ j hj d := by
    let x := closedSection hj d
    let d' := glue (Set.Iio (Order.succ j)).subtypeVal_monotone.functor x
    exact FactorizationOn.extend d' (factorizationData I J' (corner d'))
  map_succ j hj d := by
    let x := closedSection hj d
    let d' := glue (Set.Iio (Order.succ j)).subtypeVal_monotone.functor x
    -- Unfold `closedSection`, `FactorizationOn.extend`, and `Factorisation.whiskerLeft`.
    change Factorisation.whiskerLeft (Set.initialSegIicIicOfLE (Order.le_succ j)).monotone.functor
      (FactorizationOn.extend d' (factorizationData I J' (corner d'))) = d
    rw [restrict_extend d' _ (Order.lt_succ_of_not_isMax hj), restrict_glue]
    apply Factorisation.ext <;> cat_disch
  lift j _hj x :=
    FactorizationOn.extend (glue (Set.Iio j).subtypeVal_monotone.functor x)
      (factorizationData I J' (corner (glue (Set.Iio j).subtypeVal_monotone.functor x)))
  map_lift j _hj x i hi := by
    -- Unfold `FactorizationOn.glue`, `extend`, and `Factorisation.whiskerLeft`.
    change Factorisation.whiskerLeft (Set.initialSegIicIicOfLE hi.le).monotone.functor
      (FactorizationOn.extend (glue (Set.Iio j).subtypeVal_monotone.functor x)
        (factorizationData I J' (corner (glue (Set.Iio j).subtypeVal_monotone.functor x)))) =
      x.val (Opposite.op ⟨i, hi⟩)
    rw [restrict_extend, restrict_glue]

/-- The compatible family of interval factorizations chosen by transfinite recursion. -/
-- Assembly’s stage equations unfold this chosen compatible section.
@[expose]
noncomputable def transfiniteSection [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :
    (factorizationPresheaf φ).sections :=
  (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk
    (initial (φ := φ) (I := I) (J' := J'))

end CategoryTheory.MorphismProperty.WellOrder.FactorizationOn
