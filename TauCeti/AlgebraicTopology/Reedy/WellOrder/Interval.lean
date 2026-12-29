/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Latching
public import Mathlib.Order.Interval.Set.SuccPred
public import Mathlib.CategoryTheory.SmallObject.Iteration.FunctorOfCocone
public import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-!
# Extending natural transformations to a last vertex

`SmallObject.SuccStruct.ofCocone` appends a last vertex to a diagram on `Set.Iio j`.
This file records when compatible natural transformations extend along that construction.
The two directions are used for the two maps in a factorization and for diagonal lifts.
The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C]

/-- Heterogeneous equality of natural transformations from componentwise equality. -/
lemma heq_of_heq_app {D : Type w} [Category D] {F G H K : D ⥤ C}
    (hF : F = G) (hH : H = K) (α : F ⟶ H) (β : G ⟶ K)
    (happ : ∀ a, α.app a ≍ β.app a) : α ≍ β := by
  cases hF
  cases hH
  apply heq_of_eq
  apply NatTrans.ext
  funext a
  exact eq_of_heq (happ a)

end CategoryTheory.NatTrans

namespace CategoryTheory.MorphismProperty.WellOrder

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- Restrict an ambient diagram to `Set.Iic j`. -/
abbrev iicDiagram (X : J ⥤ C) (j : J) : Set.Iic j ⥤ C :=
  (Set.initialSegIic j).monotone.functor ⋙ X

/-- A natural transformation between diagrams on the empty strict interval below a bottom
stage. -/
def natTransIioBot [OrderBot J] {X Y : Set.Iio (⊥ : J) ⥤ C} : X ⟶ Y where
  app := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
  naturality := by
    intro ⟨i, hi⟩
    exact (not_lt_bot hi).elim

/-- Inclusion of a closed interval into the strict interval of a later stage. -/
-- Restriction map statements require this embedding to compute on objects.
@[expose]
def iicToIio {i j : J} (h : i < j) : Set.Iic i →o Set.Iio j where
  toFun k := ⟨k.val, lt_of_le_of_lt k.property h⟩
  monotone' _ _ h := h

/-- The value of the closed-to-strict interval inclusion. -/
@[simp]
lemma iicToIio_apply {i j : J} (h : i < j) (k : Set.Iic i) :
    iicToIio h k = ⟨k.val, lt_of_le_of_lt k.property h⟩ := (rfl)

/-- The image of a closed-interval element lies below the strict interval's top. -/
lemma iicToIio_le {i j : J} (hi : i < j) (a : Set.Iic i) :
    iicToIio hi a ≤ ⟨i, hi⟩ := a.property

/-- A strict lower element regarded as an element below the top of `Set.Iic j`. -/
-- Appended-cocone statements require this strict-prefix inclusion to compute on objects.
@[expose]
def topIio (s : J) (hs : s < j) : Set.Iio (⟨j, le_rfl⟩ : Set.Iic j) :=
  ⟨⟨s, hs.le⟩, hs⟩

/-- The order isomorphism between a closed interval and its successor's strict interval. -/
-- Reindexing map statements require this equivalence to compute on objects.
@[expose]
def iicIioSuccEquiv [SuccOrder J] {j : J} (hj : ¬IsMax j) :
    Set.Iic j ≃o Set.Iio (Order.succ j) where
  toFun k := ⟨k.val, (Order.lt_succ_iff_of_not_isMax hj).2 k.property⟩
  invFun k := ⟨k.val, (Order.lt_succ_iff_of_not_isMax hj).1 k.property⟩
  left_inv k := by
    -- The two interval maps preserve the underlying value.
    exact Subtype.ext rfl
  right_inv k := by
    -- The two interval maps preserve the underlying value.
    exact Subtype.ext rfl
  map_rel_iff' := by
    intro k l
    -- Both interval maps preserve the underlying order relation.
    rfl

/-- The inverse successor-interval equivalence on an element. -/
@[simp]
lemma iicIioSuccEquiv_symm_apply [SuccOrder J] {j : J} (hj : ¬IsMax j)
    (k : Set.Iio (Order.succ j)) :
    (iicIioSuccEquiv hj).symm k =
      ⟨k.val, (Order.lt_succ_iff_of_not_isMax hj).1 k.property⟩ := (rfl)

/-- The source latching diagrams agree under the closed-interval index comparison. -/
def iicTopLatchingDiagramIso (X : J ⥤ C) (j : J) :
    (iicTopLatchingEquivalence j).functor ⋙ latchingDiagram (⊤ : MorphismProperty J) j ⋙ X ≅
      latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro a b f
    simp only [Functor.comp_map, Iso.refl_hom]
    exact (Category.comp_id _).trans <|
      (congrArg (fun q ↦ X.map q) (Subsingleton.elim _ _)).trans (Category.id_comp _).symm)

/-- The forward component of the latching-diagram comparison. -/
@[simp]
lemma iicTopLatchingDiagramIso_hom_app (X : J ⥤ C) (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) :
    (iicTopLatchingDiagramIso X j).hom.app u = 𝟙 _ := (rfl)

/-- The inverse component of the latching-diagram comparison. -/
@[simp]
lemma iicTopLatchingDiagramIso_inv_app (X : J ⥤ C) (j : J)
    (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) :
    (iicTopLatchingDiagramIso X j).inv.app u = 𝟙 _ := (rfl)

/-- The source latching objects agree under the closed-interval index comparison. -/
noncomputable def iicTopLatchingObjIso (X : J ⥤ C) (j : J)
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      iicDiagram X j)] :
    MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j)
      ⟨j, le_rfl⟩ ≅ MorphismProperty.latchingObj (⊤ : MorphismProperty J) X j :=
  HasColimit.isoOfEquivalence (iicTopLatchingEquivalence j) (iicTopLatchingDiagramIso X j)

/-- The injection formula for the latching-object comparison. -/
@[reassoc (attr := simp)]
lemma ι_iicTopLatchingObjIso_hom (X : J ⥤ C) (j : J)
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      iicDiagram X j)]
    (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j))
      (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) :
    colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙
      iicDiagram X j) u ≫ (iicTopLatchingObjIso X j).hom =
    colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)
      ((iicTopLatchingEquivalence j).functor.obj u) := by
  rw [iicTopLatchingObjIso, HasColimit.ι_isoOfEquivalence_hom]
  exact Category.id_comp _



private lemma lt_or_eq_and_lt_or_eq_of_le_of_le {i₁ i₂ j : J}
    (f : i₁ ≤ i₂) (hi₂ : i₂ ≤ j) :
    i₂ < j ∨ (i₂ = j ∧ (i₁ < j ∨ i₁ = j)) := by
  rcases lt_or_eq_of_le hi₂ with h₂ | rfl
  · exact Or.inl h₂
  · exact Or.inr ⟨rfl, lt_or_eq_of_le f⟩

namespace ToLast

variable {j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : restriction X j ⟶ Z)
  (c : Cocone Z) (top : X.obj j ⟶ c.pt)

/-- The components of a natural transformation into an appended cocone. -/
private def app (i : J) (hi : i ≤ j) : X.obj i ⟶ (ofCocone c).obj ⟨i, hi⟩ :=
  if h : i < j then
    τ.app ⟨i, h⟩ ≫ (ofCoconeObjIso c i h).inv
  else
    have h' : i = j := le_antisymm hi (by simpa using h)
    eqToHom (by
      subst h'
      -- The transport is along the resulting reflexive index equality.
      rfl) ≫ top ≫ (ofCoconeObjIsoPt c).inv ≫
      eqToHom (by
      subst h'
      -- The transport is along the resulting reflexive index equality.
      rfl)

/-- Compatibility needed at the appended vertex. -/
-- Appending a natural transformation needs this compatibility predicate to unfold.
@[expose, implicit_reducible]
def Compatible : Prop := ∀ (i : J) (hi : i < j),
  X.map (homOfLE hi.le) ≫ top = τ.app ⟨i, hi⟩ ≫ c.ι.app ⟨i, hi⟩

private lemma naturality (h : Compatible τ c top) {i₁ i₂ : J} (f : i₁ ≤ i₂) (hi₂ : i₂ ≤ j) :
    X.map (homOfLE f) ≫ app τ c top i₂ hi₂ =
      app τ c top i₁ (f.trans hi₂) ≫
        (ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩) := by
  rcases lt_or_eq_and_lt_or_eq_of_le_of_le f hi₂ with h₂ | ⟨rfl, h₁ | h₁'⟩
  · rw [app, app, dite_eq_left h₂, dite_eq_left (lt_of_le_of_lt f h₂),
      ofCocone_map c i₁ i₂ f h₂]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    convert congrArg (fun q ↦ q ≫ (ofCoconeObjIso c i₂ h₂).inv)
      (τ.naturality (homOfLE f :
        (⟨i₁, lt_of_le_of_lt f h₂⟩ : Set.Iio j) ⟶ ⟨i₂, h₂⟩)) using 1 <;>
      simp
  · rw [app, app, dite_eq_right (by simp), dite_eq_left h₁, ofCocone_map_to_top]
    simpa [Category.assoc] using
        congrArg (fun q ↦ q ≫ (ofCoconeObjIsoPt c).inv) (h i₁ h₁)
  · subst h₁'
    simp [app]

end ToLast

/-- Extend a natural transformation into an appended cocone. -/
def toLast {j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : restriction X j ⟶ Z)
    (c : Cocone Z) (top : X.obj j ⟶ c.pt) (h : ToLast.Compatible τ c top) :
    iicDiagram X j ⟶ ofCocone c where
  app i := ToLast.app τ c top i.val i.property
  naturality {_i₁ i₂} f := ToLast.naturality τ c top h (leOfHom f) i₂.property

namespace FromLast

variable {j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : Z ⟶ restriction Y j)
  (c : Cocone Z) (top : c.pt ⟶ Y.obj j)

/-- The components of a natural transformation out of an appended cocone. -/
private def app (i : J) (hi : i ≤ j) : (ofCocone c).obj ⟨i, hi⟩ ⟶ Y.obj i :=
  if h : i < j then
    (ofCoconeObjIso c i h).hom ≫ τ.app ⟨i, h⟩
  else
    have h' : i = j := le_antisymm hi (by simpa using h)
    eqToHom (by
      subst h'
      -- The transport is along the resulting reflexive index equality.
      rfl) ≫ (ofCoconeObjIsoPt c).hom ≫ top ≫
      eqToHom (by rw [← h'])

/-- Compatibility needed at the appended vertex. -/
-- Appending a natural transformation needs this compatibility predicate to unfold.
@[expose, implicit_reducible]
def Compatible : Prop := ∀ (i : J) (hi : i < j),
  c.ι.app ⟨i, hi⟩ ≫ top = τ.app ⟨i, hi⟩ ≫ Y.map (homOfLE hi.le)

private lemma naturality (h : Compatible τ c top) {i₁ i₂ : J} (f : i₁ ≤ i₂) (hi₂ : i₂ ≤ j) :
    (ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩) ≫
      app τ c top i₂ hi₂ = app τ c top i₁ (f.trans hi₂) ≫ Y.map (homOfLE f) := by
  rcases lt_or_eq_and_lt_or_eq_of_le_of_le f hi₂ with h₂ | ⟨rfl, h₁ | h₁'⟩
  · rw [app, app, dite_eq_left h₂, dite_eq_left (lt_of_le_of_lt f h₂),
      ofCocone_map c i₁ i₂ f h₂]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    convert congrArg (fun q ↦ (ofCoconeObjIso c i₁ (lt_of_le_of_lt f h₂)).hom ≫ q)
      (τ.naturality (homOfLE f :
        (⟨i₁, lt_of_le_of_lt f h₂⟩ : Set.Iio j) ⟶ ⟨i₂, h₂⟩)) using 1 <;>
      simp
  · rw [app, app, dite_eq_right (by simp), dite_eq_left h₁, ofCocone_map_to_top]
    simpa [Category.assoc] using
        congrArg (fun q ↦ (ofCoconeObjIso c i₁ h₁).hom ≫ q) (h i₁ h₁)
  · subst h₁'
    simp [app]

end FromLast

/-- Extend a natural transformation out of an appended cocone. -/
def fromLast {j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : Z ⟶ restriction Y j)
    (c : Cocone Z) (top : c.pt ⟶ Y.obj j) (h : FromLast.Compatible τ c top) :
    ofCocone c ⟶ iicDiagram Y j where
  app i := FromLast.app τ c top i.val i.property
  naturality {_i₁ i₂} f := FromLast.naturality τ c top h (leOfHom f) i₂.property

end CategoryTheory.MorphismProperty.WellOrder

namespace CategoryTheory.MorphismProperty.WellOrder

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The component of an appended incoming map below the last vertex. -/
@[simp]
lemma toLast_app_of_lt {j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C}
    (τ : restriction X j ⟶ Z) (c : Cocone Z) (top : X.obj j ⟶ c.pt)
    (h : ToLast.Compatible τ c top) (i : J) (hi : i < j) :
    (toLast τ c top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩ ≫ (ofCoconeObjIso c i hi).inv := by
  dsimp [toLast, ToLast.app]
  rw [dite_eq_left hi]

/-- The component of an appended incoming map at the last vertex. -/
@[simp]
lemma toLast_app_top {j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C}
    (τ : restriction X j ⟶ Z) (c : Cocone Z) (top : X.obj j ⟶ c.pt)
    (h : ToLast.Compatible τ c top) :
    (toLast τ c top h).app ⟨j, by simp⟩ = top ≫ (ofCoconeObjIsoPt c).inv := by
  dsimp [toLast, ToLast.app]
  rw [dite_eq_right (by simp)]
  simp

/-- The component of an appended outgoing map below the last vertex. -/
@[simp]
lemma fromLast_app_of_lt {j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C}
    (τ : Z ⟶ restriction Y j) (c : Cocone Z) (top : c.pt ⟶ Y.obj j)
    (h : FromLast.Compatible τ c top) (i : J) (hi : i < j) :
    (fromLast τ c top h).app ⟨i, hi.le⟩ = (ofCoconeObjIso c i hi).hom ≫ τ.app ⟨i, hi⟩ := by
  dsimp [fromLast, FromLast.app]
  rw [dite_eq_left hi]

/-- The component of an appended outgoing map at the last vertex. -/
@[simp]
lemma fromLast_app_top {j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C}
    (τ : Z ⟶ restriction Y j) (c : Cocone Z) (top : c.pt ⟶ Y.obj j)
    (h : FromLast.Compatible τ c top) :
    (fromLast τ c top h).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt c).hom ≫ top := by
  dsimp [fromLast, FromLast.app]
  rw [dite_eq_right (by simp)]
  simp

end CategoryTheory.MorphismProperty.WellOrder

namespace CategoryTheory.MorphismProperty.WellOrder

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The canonical cocone with last vertex `X.obj j`. -/
-- The type of `toLastFixed` needs the point of this cocone to compute to `X.obj j`.
@[expose, implicit_reducible]
def fixedCocone (X : J ⥤ C) (j : J) : Cocone (restriction X j) :=
  (Set.principalSegIio j).cocone X

/-- Comparison from an appended fixed diagram to the diagram on the closed interval. -/
private def ofCoconeFixedIso (X : J ⥤ C) (j : J) : ofCocone (fixedCocone X j) ≅ iicDiagram X j where
  hom := fromLast (𝟙 _) (fixedCocone X j) (𝟙 _) (by
    intro i hi
    simp [fixedCocone])
  inv := toLast (𝟙 _) (fixedCocone X j) (𝟙 _) (by
    intro i hi
    simp [fixedCocone])
  hom_inv_id := by
    apply NatTrans.ext
    funext ⟨i, hi⟩
    by_cases h : i < j
    · rw [NatTrans.comp_app, fromLast_app_of_lt _ _ _ _ i h,
        toLast_app_of_lt _ _ _ _ i h]
      simp
    · obtain rfl : i = j := le_antisymm hi (by simpa using h)
      simp
  inv_hom_id := by
    apply NatTrans.ext
    funext ⟨i, hi⟩
    by_cases h : i < j
    · rw [NatTrans.comp_app, toLast_app_of_lt _ _ _ _ i h,
        fromLast_app_of_lt _ _ _ _ i h]
      simp
    · obtain rfl : i = j := le_antisymm hi (by simpa using h)
      simp

@[simp]
private lemma ofCoconeFixedIso_hom_app_of_lt (X : J ⥤ C) (j i : J) (hi : i < j) :
    (ofCoconeFixedIso X j).hom.app ⟨i, hi.le⟩ =
      (ofCoconeObjIso (fixedCocone X j) i hi).hom := by
  dsimp only [ofCoconeFixedIso]
  rw [fromLast_app_of_lt _ _ _ _ i hi]
  simp

@[simp]
private lemma ofCoconeFixedIso_hom_app_top (X : J ⥤ C) (j : J) :
    (ofCoconeFixedIso X j).hom.app ⟨j, by simp⟩ =
      (ofCoconeObjIsoPt (fixedCocone X j)).hom := by
  dsimp only [ofCoconeFixedIso]
  rw [fromLast_app_top]
  simp

/-- Append a natural transformation between fixed diagrams, without changing its old components. -/
def toLastFixed {j : J} {T X : J ⥤ C} (τ : restriction T j ⟶ restriction X j)
    (top : T.obj j ⟶ X.obj j) (h : ToLast.Compatible τ (fixedCocone X j) top) :
    iicDiagram T j ⟶ iicDiagram X j :=
  toLast τ (fixedCocone X j) top h ≫ (ofCoconeFixedIso X j).hom

/-- The old component of an appended map between fixed diagrams. -/
@[simp]
lemma toLastFixed_app_of_lt {j : J} {T X : J ⥤ C}
    (τ : restriction T j ⟶ restriction X j) (top : T.obj j ⟶ X.obj j)
    (h : ToLast.Compatible τ (fixedCocone X j) top) (i : J) (hi : i < j) :
    (toLastFixed τ top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩ := by
  rw [toLastFixed, NatTrans.comp_app,
    toLast_app_of_lt τ (fixedCocone X j) top h i hi,
    ofCoconeFixedIso_hom_app_of_lt X j i hi]
  simp

/-- The new component of an appended map between fixed diagrams. -/
@[simp]
lemma toLastFixed_app_top {j : J} {T X : J ⥤ C}
    (τ : restriction T j ⟶ restriction X j) (top : T.obj j ⟶ X.obj j)
    (h : ToLast.Compatible τ (fixedCocone X j) top) :
    (toLastFixed τ top h).app ⟨j, by simp⟩ = top := by
  rw [toLastFixed, NatTrans.comp_app, toLast_app_top, ofCoconeFixedIso_hom_app_top]
  simp

end CategoryTheory.MorphismProperty.WellOrder
