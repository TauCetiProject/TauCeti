/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Basic
public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Glue
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Mathlib.Order.SuccPred.Limit

import TauCeti.CategoryTheory.NatTrans
import TauCeti.Order.Interval.Set.Basic
import Mathlib.CategoryTheory.PEmpty
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-!
# Transfinite recursion for factorizations on a well-order

Let `φ` be a map of diagrams on a well-order `J`, and suppose that every morphism of `C` factors as
one in `I` followed by one in `J'`. This file constructs, by transfinite recursion, a compatible
family of factorizations of the restrictions of `φ` to the closed initial intervals of `J`
(`CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection`). Its characteristic
property is that the factorization on `Set.Iic j` extends the glued factorization on `Set.Iio j` by
a factorization of one relative latching map
(`CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendsPrefix_transfiniteSection`).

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
      (Factorisation.whiskerLeft (Set.iicToIio hi).monotone.functor d).mid := by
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
      Factorisation.whiskerLeft (Set.iicToIio hi).monotone.functor d := by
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
private def empty [OrderBot J] : Factorisation (subsetMap φ (Set.Iio (⊥ : J))) where
  mid := functorOfIsEmpty _ _
  ι := (Functor.isEmptyExt _ _).hom
  π := (Functor.isEmptyExt _ _).hom
  ι_π := by
    ext a
    exact isEmptyElim a

/-- The compatible family on `Set.Iio (Order.succ j)` obtained by restricting a factorization `d` on
`Set.Iic j` to each `Set.Iic i` with `i < Order.succ j`. -/
private abbrev closedSection [SuccOrder J] {j : J} (hj : ¬IsMax j)
    (d : Factorisation (subsetMap φ (Set.Iic j))) :
    ((Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op ⋙
      factorizationPresheaf φ).sections where
  val := fun ⟨i, hi⟩ ↦ Factorisation.whiskerLeft (Set.initialSegIicIicOfLE
    ((Order.lt_succ_iff_of_not_isMax hj).1 hi)).monotone.functor d
  property := by
    intro i₁ i₂ f
    apply Factorisation.ext <;> cat_disch

/-- The factorization on `Set.Iio j` glued from the stages before `j` of a section. -/
noncomputable abbrev prefixFactorization (x : (factorizationPresheaf φ).sections) (j : J) :
    Factorisation (subsetMap φ (Set.Iio j)) :=
  glue (Set.Iio j).subtypeVal_monotone.functor
    ((Set.Iio j).subtypeVal_monotone.functor.op.sectionsPrecomp x)

private lemma prefixFactorization_bot [OrderBot J] (x : (factorizationPresheaf φ).sections) :
    prefixFactorization x (⊥ : J) = empty := by
  have hZ : (prefixFactorization x (⊥ : J)).mid = (empty (φ := φ)).mid := by
    refine CategoryTheory.Functor.hext
      (fun a ↦ (not_lt_bot a.property).elim) ?_
    intro a
    exact (not_lt_bot a.property).elim
  apply Factorisation.ext hZ
  -- The empty source diagram is definitionally unchanged.
  · refine NatTrans.heq_of_heq_app rfl hZ _ _ ?_
    intro a
    exact (not_lt_bot a.property).elim
  -- The empty target diagram is definitionally unchanged.
  · refine NatTrans.heq_of_heq_app hZ rfl _ _ ?_
    intro a
    exact (not_lt_bot a.property).elim

variable (I J') in
/-- The stage `j` of a section extends the glued factorization on `Set.Iio j`, by a factorization of
its corner as a morphism in `I` followed by one in `J'`. -/
def ExtendsPrefix (x : (factorizationPresheaf φ).sections) (j : J)
    [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C] : Prop :=
  ∃ hf : MapFactorizationData I J' (corner (prefixFactorization x j)),
    x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf

/-- The defining property of `ExtendsPrefix`. -/
lemma extendsPrefix_iff (x : (factorizationPresheaf φ).sections) (j : J)
    [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C] :
    ExtendsPrefix I J' x j ↔
      ∃ hf : MapFactorizationData I J' (corner (prefixFactorization x j)),
        x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf :=
  Iff.rfl

variable [∀ j : J, HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory C]
  [HasPushouts C] [HasFactorization I J']

/-- The factorization at the least stage. -/
private noncomputable def botFactorization [OrderBot J] :
    Factorisation (subsetMap φ (Set.Iic (⊥ : J))) :=
  FactorizationOn.extend empty (factorizationData I J' (corner (empty (φ := φ))))

/-- Successor and limit data for constructing a factorization by transfinite recursion. -/
private noncomputable def inductionData [SuccOrder J] :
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
noncomputable def transfiniteSection [OrderBot J] [SuccOrder J] [WellFoundedLT J] :
    (factorizationPresheaf φ).sections :=
  (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk
    (botFactorization (φ := φ) (I := I) (J' := J'))

/-- A section extends its prefix at `j` if its stage `j` is the chosen extension of the
factorization glued from a family `y` that agrees with the section before `j`. -/
private lemma ExtendsPrefix.of_eq {x : (factorizationPresheaf φ).sections} {j : J}
    {y : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙ factorizationPresheaf φ).sections}
    (hy : ∀ (i : J) (hi : i < j), y.val (Opposite.op ⟨i, hi⟩) = x.val (Opposite.op i))
    (h : x.val (Opposite.op j) =
      FactorizationOn.extend (glue (Set.Iio j).subtypeVal_monotone.functor y)
        (factorizationData I J' (corner (glue (Set.Iio j).subtypeVal_monotone.functor y)))) :
    ExtendsPrefix I J' x j := by
  obtain rfl : y = (Set.Iio j).subtypeVal_monotone.functor.op.sectionsPrecomp x :=
    Subtype.ext (funext fun i ↦ hy i.unop.val i.unop.property)
  exact ⟨_, h⟩

section Stages

variable [OrderBot J] [SuccOrder J] [WellFoundedLT J]

private lemma extendsPrefix_transfiniteSection_bot :
    ExtendsPrefix I J' (transfiniteSection (φ := φ) (I := I) (J' := J')) (⊥ : J) := by
  rw [extendsPrefix_iff, prefixFactorization_bot]
  exact ⟨_, (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk_val_op_bot botFactorization⟩

private lemma extendsPrefix_transfiniteSection_succ (j : J) (hj : ¬IsMax j) :
    ExtendsPrefix I J' (transfiniteSection (φ := φ) (I := I) (J' := J')) (Order.succ j) := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  have hx (i : J) (hi : i ≤ Order.succ j) :
      (factorizationPresheaf φ).map (homOfLE hi).op (x.val (Opposite.op (Order.succ j))) =
        x.val (Opposite.op i) := x.property (homOfLE hi).op
  have he := (default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
    (botFactorization (φ := φ) (I := I) (J' := J')) (Order.succ j)).map_succ j
      (Order.lt_succ_of_not_isMax hj)
  simp only [homOfLE_refl, op_id, Functor.map_id, id_apply] at he
  refine .of_eq (y := closedSection hj (x.val (Opposite.op j))) (fun i hi ↦ ?_) ?_
  · -- `closedSection` restricts the stage `j`, as `factorizationPresheaf` does.
    exact x.property (homOfLE ((Order.lt_succ_iff_of_not_isMax hj).1 hi)).op
  · rw [← hx j (Order.le_succ j)]
    -- The stages of `transfiniteSection` are the values of the extensions, and the successor step
    -- of `inductionData` is the extension of the family glued from `closedSection`.
    exact he

private lemma extendsPrefix_transfiniteSection_of_isSuccLimit (j : J) (hj : Order.IsSuccLimit j) :
    ExtendsPrefix I J' (transfiniteSection (φ := φ) (I := I) (J' := J')) j := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  have he := (default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
    (botFactorization (φ := φ) (I := I) (J' := J')) j).map_limit j hj le_rfl
  simp only [homOfLE_refl, op_id, Functor.map_id, id_apply] at he
  -- The stages of `transfiniteSection` are the values of the extensions, and the limit step of
  -- `inductionData` is the extension of the glued family.
  exact .of_eq (fun i hi ↦ x.property (homOfLE hi.le).op) he

/-- **The stages of the transfinite recursion.** Every stage of `transfiniteSection` extends the
factorization glued from the earlier stages by a factorization of its corner. -/
lemma extendsPrefix_transfiniteSection (j : J) :
    ExtendsPrefix I J' (transfiniteSection (φ := φ) (I := I) (J' := J')) j := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl : j = ⊥ := by simpa using hj
    exact extendsPrefix_transfiniteSection_bot
  | succ j hj _ => exact extendsPrefix_transfiniteSection_succ j hj
  | isSuccLimit j hj => exact extendsPrefix_transfiniteSection_of_isSuccLimit j hj

end Stages

end CategoryTheory.MorphismProperty.WellOrder.FactorizationOn
