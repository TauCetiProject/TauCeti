/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Functors carrying one class of morphisms into another

A functor `F : C ⥤ D` carries a class `P` of morphisms of `C` into a class `Q` of morphisms of
`D` when `P ≤ Q.inverseImage F`. This file shows that the condition passes to the opposite
functor and to the functors induced by `F` on over and under categories, for the classes of
morphisms whose underlying morphism lies in `P` or `Q`. The change-of-base functors `Over.map x`
and `Under.map x` do not change underlying morphisms, so they carry each such class into itself.
-/

public section

universe v v' u u'

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {P : MorphismProperty C} {Q : MorphismProperty D} {F : C ⥤ D}

/-- If `F` carries `P` into `Q`, then `F.op` carries `P.op` into `Q.op`. -/
lemma op_le_inverseImage_op (h : P ≤ Q.inverseImage F) : P.op ≤ Q.op.inverseImage F.op := by
  rw [← op_inverseImage]
  exact fun _ _ f hf ↦ h f.unop hf

/-- If `F` carries `P` into `Q`, then `Over.post F : Over X ⥤ Over (F.obj X)` carries morphisms
over `X` in `P` to morphisms over `F.obj X` in `Q`. -/
lemma over_le_inverseImage_post (h : P ≤ Q.inverseImage F) (X : C) :
    P.over ≤ Q.over.inverseImage (Over.post (X := X) F) := by
  intro A B f hf
  rw [over_iff] at hf
  simpa using h f.left hf

/-- If `F` carries `P` into `Q`, then `Under.post F : Under X ⥤ Under (F.obj X)` carries
morphisms under `X` in `P` to morphisms under `F.obj X` in `Q`. -/
lemma under_le_inverseImage_post (h : P ≤ Q.inverseImage F) (X : C) :
    P.under ≤ Q.under.inverseImage (Under.post (X := X) F) := by
  intro A B f hf
  rw [under_iff] at hf
  simpa using h f.right hf

/-- For `x : X ⟶ Y`, a morphism over `X` is in `P` exactly when its image under
`Over.map x : Over X ⥤ Over Y` is. -/
@[simp]
lemma inverseImage_over_map (P : MorphismProperty C) {X Y : C} (x : X ⟶ Y) :
    P.over.inverseImage (Over.map x) = P.over := by
  ext A B f
  simp

/-- For `x : X ⟶ Y`, a morphism under `Y` is in `P` exactly when its image under
`Under.map x : Under Y ⥤ Under X` is. -/
@[simp]
lemma inverseImage_under_map (P : MorphismProperty C) {X Y : C} (x : X ⟶ Y) :
    P.under.inverseImage (Under.map x) = P.under := by
  ext A B f
  simp

end CategoryTheory.MorphismProperty
