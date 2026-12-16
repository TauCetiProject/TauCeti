/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Small object arguments in locally presentable categories

The domains of a small family of arrows have a common bound on their presentability ranks.
At that regular cardinal, each domain sees the colimit of the cell attachment sequence.
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

/-- A union of two small families of arrows is small. -/
instance isSmall_sup {C : Type u} [Category.{v} C] (P Q : MorphismProperty C)
    [IsSmall.{w} P] [IsSmall.{w} Q] : IsSmall.{w} (P ⊔ Q) := by
  rw [sup_eq_iSup]
  have (b : Bool) : IsSmall.{w} (bif b then P else Q) := by
    cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> infer_instance
  infer_instance

/-- Every small family of arrows in a locally presentable category admits the small object
argument. The domains need not be finitely presentable. -/
instance hasSmallObjectArgument_of_isSmall {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (T : MorphismProperty C) [IsSmall.{w} T] :
    HasSmallObjectArgument.{w} T := by
  let P := ObjectProperty.ofObj fun i : T.toSet ↦ i.val.left
  obtain ⟨κ, hκ, h⟩ := ObjectProperty.le_isCardinalPresentable.{w} P
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType hκ.out.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ, inferInstance, inferInstance,
    { preservesColimit {A B X Y} i hi f hf := by
        have := (isCardinalPresentable_iff κ A).1
          (h A (ObjectProperty.ofObj_apply _ (⟨Arrow.mk i, hi⟩ : T.toSet)))
        have := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
        infer_instance }⟩

end CategoryTheory.MorphismProperty
