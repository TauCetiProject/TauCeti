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

/-- A diagonal lift on a subset, with fixed global square boundaries. -/
@[ext]
structure LiftOn {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)
    (sq : a ≫ π = φ ≫ b) (s : Set J) where
  /-- The diagonal lift on this subset. -/
  l : subsetDiagram T s ⟶ subsetDiagram X s
  fac_left : subsetMap φ s ≫ l = subsetMap a s
  fac_right : l ≫ subsetMap π s = subsetMap b s

namespace LiftOn

variable {S T X Y : J ⥤ C} {φ : S ⟶ T} {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y}
  {sq : a ≫ π = φ ≫ b} {j : J}

/-- Reindex a natural transformation on a strict interval to upstream latching indices. -/
def reindex {S T : J ⥤ C} (τ : subsetDiagram S (Set.Iio j) ⟶ subsetDiagram T (Set.Iio j)) :
    latchingDiagram (⊤ : MorphismProperty J) j ⋙ S ⟶
      latchingDiagram (⊤ : MorphismProperty J) j ⋙ T where
  app u := τ.app ((latchingIndexIioEquivalence j).inverse.obj u)
  naturality _ _ f := τ.naturality ((latchingIndexIioEquivalence j).inverse.map f)

/-- The upper map of the upstream corner lifting square at the new stage. -/
noncomputable def upper (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] :
    relativeLatchingObj (⊤ : MorphismProperty J) j φ ⟶ X.obj j :=
  pushout.desc (a.app j) (colimMap (reindex d.l) ≫ MorphismProperty.latchingMap ⊤ X j) (by
    apply colimit.hom_ext
    intro u
    simp only [MorphismProperty.ι_latchingMap_assoc, MorphismProperty.ι_latchingMap,
      MorphismProperty.ι_latchingObjMap_assoc, ι_colimMap_assoc, reindex]
    change S.map u.obj.hom ≫ a.app j = φ.app u.obj.left ≫
      (reindex d.l).app u ≫ X.map u.obj.hom
    have hf := congr_app d.fac_left ((latchingIndexIioEquivalence j).inverse.obj u)
    change φ.app u.obj.left ≫ (reindex d.l).app u = a.app u.obj.left at hf
    rw [← Category.assoc, hf]
    exact a.naturality u.obj.hom)

@[simp, reassoc]
lemma inl_upper (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] :
    pushout.inl (MorphismProperty.latchingMap ⊤ S j) (latchingObjMap ⊤ j φ) ≫
      upper d = a.app j := by
  exact pushout.inl_desc _ _ _

@[simp, reassoc]
lemma inr_upper (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] :
    pushout.inr (MorphismProperty.latchingMap ⊤ S j) (latchingObjMap ⊤ j φ) ≫
      upper d = colimMap (reindex d.l) ≫ MorphismProperty.latchingMap ⊤ X j := by
  exact pushout.inr_desc _ _ _

/-- The upstream corner lifting square at the new stage. -/
lemma cornerSquare (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] :
    CommSq (upper d) (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j) (b.app j) := by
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
    change (reindex d.l).app u ≫ X.map u.obj.hom ≫ π.app j =
      T.map u.obj.hom ≫ b.app j
    have hf := congr_app d.fac_right ((latchingIndexIioEquivalence j).inverse.obj u)
    change (reindex d.l).app u ≫ π.app u.obj.left = b.app u.obj.left at hf
    rw [b.naturality u.obj.hom, π.naturality u.obj.hom, ← Category.assoc, hf]


/-- The chosen lift of the upstream corner square. -/
noncomputable def newLift (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    T.obj j ⟶ X.obj j :=
  let _ := hlift
  (cornerSquare d).lift

lemma corner_newLift (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    MorphismProperty.relativeLatchingMap ⊤ j φ ≫ newLift d hlift =
      upper d := by
  let _ := hlift
  exact (cornerSquare d).fac_left

lemma newLift_fac_right (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    newLift d hlift ≫ π.app j = b.app j := by
  let _ := hlift
  exact (cornerSquare d).fac_right

/-- Compatibility of the upstream lift with all earlier components. -/
lemma compatible_newLift (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
    ToLast.Compatible d.l (fixedCocone X j) (newLift d hlift) := by
  intro s hs
  let u := (latchingIndexIioEquivalence j).functor.obj ⟨s, hs⟩
  change T.map u.obj.hom ≫ newLift d hlift = _
  rw [← MorphismProperty.ι_latchingMap (W := ⊤) (X := T) (j := j) u]
  slice_lhs 2 3 => rw [← MorphismProperty.inr_relativeLatchingMap (⊤ : MorphismProperty J) j φ]
  slice_lhs 3 4 => rw [corner_newLift]
  slice_lhs 2 3 => rw [inr_upper]
  slice_lhs 1 2 => rw [ι_colimMap]
  slice_lhs 2 3 => rw [MorphismProperty.ι_latchingMap]
  let s' : Set.Iio j := ⟨s, hs⟩
  change d.l.app ((latchingIndexIioEquivalence j).inverse.obj
      ((latchingIndexIioEquivalence j).functor.obj s')) ≫
    X.map ((latchingIndexIioEquivalence j).functor.obj s').obj.hom =
      d.l.app s' ≫ X.map (homOfLE hs.le)
  cases (show (latchingIndexIioEquivalence j).inverse.obj
    ((latchingIndexIioEquivalence j).functor.obj s') = s' from by
      apply Subtype.ext
      rfl)
  apply congrArg (fun q ↦ d.l.app s' ≫ X.map q)
  exact Subsingleton.elim _ _


/-- Extend a diagonal lift through one upstream relative-latching lifting problem. -/
noncomputable def extend (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) :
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

@[simp]
lemma extend_l_app (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j))
    (k : Set.Iic j) :
    (d.extend hlift).l.app k =
      (toLastFixed d.l (newLift d hlift) (compatible_newLift d hlift)).app k := rfl

end LiftOn

end HomotopicalAlgebra.Projective.WellOrder
