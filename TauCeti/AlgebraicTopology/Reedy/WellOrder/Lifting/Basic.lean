/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Interval
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Diagonal lifts on initial intervals of a well-order

A relative-latching lifting problem extends one stage at a time. The upper map of
its corner square is assembled from the old diagonal lift and the two global
commutativity equations. Appending the chosen lift preserves every old component.
The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The restriction to a subset of a commutative square of natural transformations commutes. -/
lemma commSq_subsetMap {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y)
    (a : S ⟶ X) (b : T ⟶ Y) (sq : a ≫ π = φ ≫ b) (s : Set J) :
    CommSq (subsetMap a s) (subsetMap φ s) (subsetMap π s) (subsetMap b s) :=
  Functor.map_commSq ((Functor.whiskeringLeft s J C).obj s.subtypeVal_monotone.functor)
    (CommSq.mk sq)

namespace LiftOn

variable {S T X Y : J ⥤ C} {φ : S ⟶ T} {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y}
  {sq : a ≫ π = φ ≫ b} {j : J} [HasPushouts C]

/-- Reindex a natural transformation on a strict interval to latching indices. -/
private def reindex {S T : J ⥤ C} (τ : subsetDiagram S (Set.Iio j) ⟶ subsetDiagram T (Set.Iio j)) :
    latchingDiagram (⊤ : MorphismProperty J) j ⋙ S ⟶
      latchingDiagram (⊤ : MorphismProperty J) j ⋙ T where
  app u := τ.app ((latchingIndexIioEquivalence j).inverse.obj u)
  naturality _ _ f := τ.naturality ((latchingIndexIioEquivalence j).inverse.map f)

section LatchingColimits

variable [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
  [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
  [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]

/-- The upper map of the corner lifting square at the new stage. -/
private noncomputable def upper (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct) :
    relativeLatchingObj (⊤ : MorphismProperty J) j φ ⟶ X.obj j :=
  pushout.desc (a.app j) (colimMap (reindex d.l) ≫ MorphismProperty.latchingMap ⊤ X j) (by
    apply colimit.hom_ext
    intro u
    simp only [MorphismProperty.ι_latchingMap_assoc, MorphismProperty.ι_latchingMap,
      MorphismProperty.ι_latchingObjMap_assoc, ι_colimMap_assoc, reindex]
    -- Unfold `reindex`, `subsetDiagram`, and `subsetMap`.
    change S.map u.obj.hom ≫ a.app j = φ.app u.obj.left ≫
      (reindex d.l).app u ≫ X.map u.obj.hom
    have hf := congr_app d.fac_left ((latchingIndexIioEquivalence j).inverse.obj u)
    -- Unfold `subsetMap` in the first lift equation.
    change φ.app u.obj.left ≫ (reindex d.l).app u = a.app u.obj.left at hf
    rw [← Category.assoc, hf]
    exact a.naturality u.obj.hom)

@[simp, reassoc]
private lemma inl_upper (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct) :
    pushout.inl (MorphismProperty.latchingMap ⊤ S j) (latchingObjMap ⊤ j φ) ≫
      upper (sq := sq) d = a.app j := by
  exact pushout.inl_desc _ _ _

@[simp, reassoc]
private lemma inr_upper (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct) :
    pushout.inr (MorphismProperty.latchingMap ⊤ S j) (latchingObjMap ⊤ j φ) ≫
      upper (sq := sq) d = colimMap (reindex d.l) ≫ MorphismProperty.latchingMap ⊤ X j := by
  exact pushout.inr_desc _ _ _

/-- The corner lifting square at the new stage. -/
private lemma commSq_relativeLatchingMap
    (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct) :
    CommSq (upper (sq := sq) d) (MorphismProperty.relativeLatchingMap ⊤ j φ)
      (π.app j) (b.app j) := by
  constructor
  apply pushout.hom_ext
  · simp only [← Category.assoc, inl_upper,
      MorphismProperty.inl_relativeLatchingMap]
    exact congr_app sq j
  · rw [← Category.assoc, ← Category.assoc, inr_upper,
      MorphismProperty.inr_relativeLatchingMap]
    apply colimit.hom_ext
    intro u
    simp only [MorphismProperty.ι_latchingMap_assoc, ι_colimMap_assoc, Category.assoc, reindex]
    -- Unfold `reindex`, `subsetDiagram`, and `subsetMap`.
    change (reindex d.l).app u ≫ X.map u.obj.hom ≫ π.app j =
      T.map u.obj.hom ≫ b.app j
    have hf := congr_app d.fac_right ((latchingIndexIioEquivalence j).inverse.obj u)
    -- Unfold `subsetMap` in the second lift equation.
    change (reindex d.l).app u ≫ π.app u.obj.left = b.app u.obj.left at hf
    rw [b.naturality u.obj.hom, π.naturality u.obj.hom, ← Category.assoc, hf]

/-- The chosen lift of the corner square. -/
private noncomputable def newLift (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct)
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    T.obj j ⟶ X.obj j :=
  let _ := hlift
  (commSq_relativeLatchingMap (sq := sq) d).lift

private lemma corner_newLift (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct)
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    MorphismProperty.relativeLatchingMap ⊤ j φ ≫ newLift (sq := sq) d hlift =
      upper (sq := sq) d := by
  let _ := hlift
  exact (commSq_relativeLatchingMap (sq := sq) d).fac_left

private lemma newLift_fac_right (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct)
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    newLift (sq := sq) d hlift ≫ π.app j = b.app j := by
  let _ := hlift
  exact (commSq_relativeLatchingMap (sq := sq) d).fac_right

/-- Compatibility of the lift with all earlier components. -/
private lemma compatible_newLift (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct)
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    ToLast.Compatible d.l (fixedCocone X j) (newLift (sq := sq) d hlift) := by
  intro s hs
  let u := (latchingIndexIioEquivalence j).functor.obj ⟨s, hs⟩
  -- Unfold `ToLast.Compatible` and the legs of `fixedCocone`.
  change T.map u.obj.hom ≫ newLift (sq := sq) d hlift = _
  rw [← MorphismProperty.ι_latchingMap (W := ⊤) (X := T) (j := j) u]
  slice_lhs 2 3 => rw [← MorphismProperty.inr_relativeLatchingMap (⊤ : MorphismProperty J) j φ]
  slice_lhs 3 4 => rw [corner_newLift]
  slice_lhs 2 3 => rw [inr_upper]
  slice_lhs 1 2 => rw [ι_colimMap]
  slice_lhs 2 3 => rw [MorphismProperty.ι_latchingMap]
  let s' : Set.Iio j := ⟨s, hs⟩
  -- Unfold the two object maps of `latchingIndexIioEquivalence`.
  change d.l.app ((latchingIndexIioEquivalence j).inverse.obj
      ((latchingIndexIioEquivalence j).functor.obj s')) ≫
    X.map ((latchingIndexIioEquivalence j).functor.obj s').obj.hom =
      d.l.app s' ≫ X.map (homOfLE hs.le)
  cases latchingIndexIioEquivalence_inverse_obj_functor_obj j s'
  apply congrArg (fun q ↦ d.l.app s' ≫ X.map q)
  exact Subsingleton.elim _ _

/-- Extend a diagonal lift through one relative-latching lifting problem. -/
noncomputable def extend (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct)
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    (commSq_subsetMap φ π a b sq (Set.Iic j)).LiftStruct where
  l := toLastFixed d.l (newLift (sq := sq) d hlift) (compatible_newLift (sq := sq) d hlift)
  fac_left := by
    apply NatTrans.ext
    funext ⟨s, hs⟩
    by_cases h : s < j
    · rw [NatTrans.comp_app, toLastFixed_app_of_lt]
      exact congr_app d.fac_left ⟨s, h⟩
    · obtain rfl : s = j := le_antisymm hs (by simpa using h)
      rw [NatTrans.comp_app, toLastFixed_app_top]
      -- Unfold `LiftOn.extend` and `subsetMap` in the first lift equation.
      change φ.app s ≫ newLift (sq := sq) d hlift = a.app s
      rw [← MorphismProperty.inl_relativeLatchingMap (W := ⊤) (j := s) (f := φ),
        Category.assoc, corner_newLift, inl_upper]
  fac_right := by
    apply NatTrans.ext
    funext ⟨s, hs⟩
    by_cases h : s < j
    · rw [NatTrans.comp_app, toLastFixed_app_of_lt]
      exact congr_app d.fac_right ⟨s, h⟩
    · obtain rfl : s = j := le_antisymm hs (by simpa using h)
      rw [NatTrans.comp_app, toLastFixed_app_top]
      exact newLift_fac_right d hlift

private lemma extend_l_app (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct)
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j))
    (k : Set.Iic j) :
    (LiftOn.extend (sq := sq) d hlift).l.app k =
      (toLastFixed d.l (newLift (sq := sq) d hlift)
        (compatible_newLift (sq := sq) d hlift)).app k := (rfl)

/-- Extending a diagonal lift preserves every component below the new stage. -/
@[simp]
lemma extend_l_app_of_lt (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct)
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j))
    (i : J) (hi : i < j) :
    (LiftOn.extend (sq := sq) d hlift).l.app ⟨i, hi.le⟩ = d.l.app ⟨i, hi⟩ := by
  rw [extend_l_app, toLastFixed_app_of_lt]

end LatchingColimits

end LiftOn

end CategoryTheory.MorphismProperty.WellOrder
