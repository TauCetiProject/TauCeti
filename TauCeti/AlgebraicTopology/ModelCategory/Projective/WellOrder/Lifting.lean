/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Factorization
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Diagonal lifts on initial intervals of a well-order

A relative-latching lifting problem extends one stage at a time. The upper map of
its corner square is assembled from the old diagonal lift and the two global
commutativity equations. Appending the chosen lift preserves every old component.
-/

-- Later map statements compute objects of these diagram functors and cocones.
@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C] [HasPushouts C]

omit [HasPushouts C] in
lemma colimMap_comp_of_hasColimit {K : Type*} [Category* K]
    {F G H : K ⥤ C} [HasColimit F] [HasColimit G] [HasColimit H]
    (τ : F ⟶ G) (υ : G ⟶ H) :
    colimMap (τ ≫ υ) = colimMap τ ≫ colimMap υ := by
  apply colimit.hom_ext
  intro k
  simp

/-- A diagonal lift on a subset, with fixed global square boundaries. -/
@[ext]
structure LiftOn {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)
    (sq : a ≫ π = φ ≫ b) (s : Set J) where
  l : subsetDiagram T s ⟶ subsetDiagram X s
  fac_left : subsetMap φ s ≫ l = subsetMap a s
  fac_right : l ≫ subsetMap π s = subsetMap b s

namespace LiftOn

omit [HasPushouts C] in
@[simp]
lemma restrictionMap_eq_subsetMap {S T : J ⥤ C} (φ : S ⟶ T) (j : J) :
    restrictionMap φ j = subsetMap φ (Set.Iio j) := by
  apply NatTrans.ext
  funext s
  rfl

variable {S T X Y : J ⥤ C} {φ : S ⟶ T} {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y}
  {sq : a ≫ π = φ ≫ b} {j : J}

/-- The upper map of the corner lifting square at the new stage. -/
noncomputable def upper (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    : pushout (latchingMap S j) (colimMap (restrictionMap φ j)) ⟶ X.obj j :=
  pushout.desc (a.app j) (colimMap d.l ≫ latchingMap X j) (by
    rw [latchingMap_naturality a j]
    simpa only [restrictionMap_eq_subsetMap, ← Category.assoc,
      ← colimMap_comp_of_hasColimit] using
      (congrArg (fun q ↦ colimMap q ≫ latchingMap X j) d.fac_left).symm)

@[simp, reassoc]
lemma inl_upper (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    : pushout.inl (latchingMap S j) (colimMap (restrictionMap φ j)) ≫ upper d = a.app j := by
  exact pushout.inl_desc _ _ _

@[simp, reassoc]
lemma inr_upper (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    :
    pushout.inr (latchingMap S j) (colimMap (restrictionMap φ j)) ≫ upper d =
      colimMap d.l ≫ latchingMap X j := by
  exact pushout.inr_desc _ _ _

/-- The corner lifting square at the new stage. -/
lemma cornerSquare (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    : CommSq (upper d) (relativeLatchingMap φ j) (π.app j) (b.app j) := by
  constructor
  apply pushout.hom_ext
  · simp only [← Category.assoc, inl_upper, pushout_inl_relativeLatchingMap]
    exact congr_app sq j
  · rw [← Category.assoc, ← Category.assoc, inr_upper, pushout_inr_relativeLatchingMap,
      Category.assoc, latchingMap_naturality, ← Category.assoc, ← colimMap_comp_of_hasColimit,
      d.fac_right]
    simpa only [restrictionMap_eq_subsetMap] using (latchingMap_naturality b j).symm

/-- The chosen lift of the new corner square. -/
noncomputable def newLift (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    (hlift : HasLiftingProperty (relativeLatchingMap φ j) (π.app j)) :
    T.obj j ⟶ X.obj j :=
  let _ := hlift
  (cornerSquare d).lift

lemma corner_newLift (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    (hlift : HasLiftingProperty (relativeLatchingMap φ j) (π.app j)) :
    relativeLatchingMap φ j ≫ newLift d hlift = upper d := by
  let _ := hlift
  exact (cornerSquare d).fac_left

lemma newLift_fac_right (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    (hlift : HasLiftingProperty (relativeLatchingMap φ j) (π.app j)) :
    newLift d hlift ≫ π.app j = b.app j := by
  let _ := hlift
  exact (cornerSquare d).fac_right

/-- Compatibility of the new lift with all earlier components. -/
lemma compatible_newLift (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    (hlift : HasLiftingProperty (relativeLatchingMap φ j) (π.app j)) :
    ToLast.Compatible d.l (fixedCocone X j) (newLift d hlift) := by
  intro s hs
  rw [← colimit_ι_latchingMap T j ⟨s, hs⟩]
  slice_lhs 2 3 => rw [← pushout_inr_relativeLatchingMap φ j]
  slice_lhs 3 4 => rw [corner_newLift]
  slice_lhs 2 3 => rw [inr_upper]
  slice_lhs 1 2 => rw [ι_colimMap]
  simp [fixedCocone, colimit_ι_latchingMap, Category.assoc]

/-- Extend a diagonal lift through one relative-latching lifting problem. -/
noncomputable def extend (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    (hlift : HasLiftingProperty (relativeLatchingMap φ j) (π.app j)) :
    LiftOn φ π a b sq (Set.Iic j) where
  l := toLastFixed d.l (newLift d hlift) (compatible_newLift d hlift)
  fac_left := by
    apply NatTrans.ext
    funext ⟨s, hs⟩
    by_cases h : s < j
    · rw [NatTrans.comp_app, toLastFixed_app_of_lt]
      exact congr_app d.fac_left ⟨s, h⟩
    · obtain rfl : s = j := le_antisymm hs (by simpa using h)
      rw [NatTrans.comp_app, toLastFixed_app_top]
      change φ.app s ≫ newLift d hlift = a.app s
      rw [← pushout_inl_relativeLatchingMap, Category.assoc, corner_newLift, inl_upper]
  fac_right := by
    apply NatTrans.ext
    funext ⟨s, hs⟩
    by_cases h : s < j
    · rw [NatTrans.comp_app, toLastFixed_app_of_lt]
      exact congr_app d.fac_right ⟨s, h⟩
    · obtain rfl : s = j := le_antisymm hs (by simpa using h)
      rw [NatTrans.comp_app, toLastFixed_app_top]
      exact newLift_fac_right d hlift

@[simp]
lemma extend_l_app (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (restriction S j)] [HasColimit (restriction T j)]
    [HasColimit (restriction X j)] [HasColimit (restriction Y j)]
    (hlift : HasLiftingProperty (relativeLatchingMap φ j) (π.app j))
    (k : Set.Iic j) :
    (d.extend hlift).l.app k =
      (toLastFixed d.l (newLift d hlift) (compatible_newLift d hlift)).app k := rfl

end LiftOn

end HomotopicalAlgebra.Projective.WellOrder
