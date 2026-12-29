/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Recursion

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

private lemma restrictIic_extend_Z (d : FactorizationOn φ (Set.Iio j))
    [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C]
    (hf : MapFactorizationData I J' (corner d)) {i : J} (hi : i < j) :
    ((d.extend hf).restrictIic hi.le).Z = (d.restrictIicOfLT hi).Z := by
    refine CategoryTheory.Functor.hext (fun a ↦ ofCocone_obj_eq (newCocone d hf)
      a.val (lt_of_le_of_lt a.property hi)) ?_
    intro a b f
    -- Unfold `FactorizationOn.restrictIic`, `restrictIicOfLT`, and `extend`.
    change (ofCocone (newCocone d hf)).map (homOfLE (leOfHom f) :
        (⟨a.val, a.property.trans hi.le⟩ : Set.Iic j) ⟶
        ⟨b.val, b.property.trans hi.le⟩) ≍
      d.Z.map (homOfLE (leOfHom f) :
        (⟨a.val, lt_of_le_of_lt (leOfHom f) (lt_of_le_of_lt b.property hi)⟩ : Set.Iio j) ⟶
        ⟨b.val, lt_of_le_of_lt b.property hi⟩)
    rw [ofCocone_map (newCocone d hf) a.val b.val (leOfHom f)
      (lt_of_le_of_lt b.property hi)]
    exact (eqToHom_comp_heq
      (d.Z.map (homOfLE (leOfHom f) :
        (⟨a.val, lt_of_le_of_lt (leOfHom f) (lt_of_le_of_lt b.property hi)⟩ :
          Set.Iio j) ⟶ ⟨b.val, lt_of_le_of_lt b.property hi⟩) ≫
        (ofCoconeObjIso (newCocone d hf) b.val
          (lt_of_le_of_lt b.property hi)).inv)
      (ofCocone_obj_eq (newCocone d hf) a.val
        (lt_of_le_of_lt a.property hi))).trans
      (comp_eqToHom_heq
        (d.Z.map (homOfLE (leOfHom f) :
          (⟨a.val, lt_of_le_of_lt (leOfHom f) (lt_of_le_of_lt b.property hi)⟩ :
            Set.Iio j) ⟶ ⟨b.val, lt_of_le_of_lt b.property hi⟩))
        (ofCocone_obj_eq (newCocone d hf) b.val
          (lt_of_le_of_lt b.property hi)).symm)

private lemma restrictIic_extend (d : FactorizationOn φ (Set.Iio j))
    [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C]
    (hf : MapFactorizationData I J' (corner d)) {i : J} (hi : i < j) :
    (d.extend hf).restrictIic hi.le = d.restrictIicOfLT hi := by
  have hZ := restrictIic_extend_Z d hf hi
  apply FactorizationOn.ext hZ
  -- The source functor of the first component is definitionally unchanged.
  · refine natTrans_heq_of_heq_app rfl hZ _ _ ?_
    intro a
    -- Unfold the first components of `restrictIic`, `restrictIicOfLT`, and `extend`.
    change (extendI d hf).app ⟨a.val, a.property.trans hi.le⟩ ≍
      d.i.app ⟨a.val, lt_of_le_of_lt a.property hi⟩
    rw [extendI_app_of_lt d hf a.val (lt_of_le_of_lt a.property hi)]
    exact comp_eqToHom_heq (d.i.app ⟨a.val, lt_of_le_of_lt a.property hi⟩)
      (ofCocone_obj_eq (newCocone d hf) a.val (lt_of_le_of_lt a.property hi)).symm
  -- The target functor of the second component is definitionally unchanged.
  · refine natTrans_heq_of_heq_app hZ rfl _ _ ?_
    intro a
    -- Unfold the second components of `restrictIic`, `restrictIicOfLT`, and `extend`.
    change (extendP d hf).app ⟨a.val, a.property.trans hi.le⟩ ≍
      d.p.app ⟨a.val, lt_of_le_of_lt a.property hi⟩
    rw [extendP_app_of_lt d hf a.val (lt_of_le_of_lt a.property hi)]
    exact eqToHom_comp_heq (d.p.app ⟨a.val, lt_of_le_of_lt a.property hi⟩)
      (ofCocone_obj_eq (newCocone d hf) a.val (lt_of_le_of_lt a.property hi))

/-- The empty factorization below the least stage. -/
def empty [OrderBot J] : FactorizationOn φ (Set.Iio (⊥ : J)) where
  Z :=
    { obj := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      map := fun {i} ↦ (not_lt_bot i.property).elim
      map_id := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      map_comp := fun {i} ↦ (not_lt_bot i.property).elim }
  i :=
    { app := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      naturality := by
        intro ⟨i, hi⟩
        exact (not_lt_bot hi).elim }
  p :=
    { app := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      naturality := by
        intro ⟨i, hi⟩
        exact (not_lt_bot hi).elim }
  fac := by
    apply NatTrans.ext
    funext ⟨i, hi⟩
    exact (not_lt_bot hi).elim

/-- The previous section determined by a factorization at a successor's predecessor. -/
abbrev closedSection [SuccOrder J] {j : J} (hj : ¬IsMax j)
    (d : FactorizationOn φ (Set.Iic j)) : ((Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op ⋙
      factorizationPresheaf φ).sections where
  val := fun ⟨i, hi⟩ ↦ d.restrictIic ((Order.lt_succ_iff_of_not_isMax hj).1 hi)
  property := by
    intro i₁ i₂ f
    apply FactorizationOn.ext <;> cat_disch

/-- The base factorization at the least stage. -/
-- Assembly’s base-stage equation unfolds this chosen factorization.
@[expose]
noncomputable def initial [OrderBot J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : FactorizationOn φ (Set.Iic (⊥ : J)) :=
  empty.extend (factorizationData I J' (corner (empty (φ := φ))))

/-- Successor and limit data for constructing a factorization by transfinite recursion. -/
-- Assembly’s successor and limit equations unfold this recursion data.
@[expose]
noncomputable def inductionData [SuccOrder J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :
    (factorizationPresheaf φ).WellOrderInductionData where
  succ j hj d := by
    let x := closedSection hj d
    let d' := glue x
    exact d'.extend (factorizationData I J' (corner d'))
  map_succ j hj d := by
    let x := closedSection hj d
    let d' := glue x
    -- Unfold `closedSection`, `FactorizationOn.extend`, and `restrictIic`.
    change (d'.extend (factorizationData I J' (corner d'))).restrictIic
      (Order.le_succ j) = d
    rw [restrictIic_extend d' _ (Order.lt_succ_of_not_isMax hj), restrictIicOfLT_glue]
    apply FactorizationOn.ext <;> cat_disch
  lift j _hj x :=
    (glue x).extend (factorizationData I J' (corner (glue x)))
  map_lift j _hj x i hi := by
    -- Unfold `FactorizationOn.glue`, `extend`, and `restrictIic`.
    change ((glue x).extend (factorizationData I J' (corner (glue x)))).restrictIic
      hi.le = x.val (Opposite.op ⟨i, hi⟩)
    rw [restrictIic_extend, restrictIicOfLT_glue]

/-- The compatible family of interval factorizations chosen by transfinite recursion. -/
-- Assembly’s stage equations unfold this chosen compatible section.
@[expose]
noncomputable def transfiniteSection [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :
    (factorizationPresheaf φ).sections :=
  (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk
    (initial (φ := φ) (I := I) (J' := J'))

end CategoryTheory.MorphismProperty.WellOrder.FactorizationOn
