/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-!
# Restricting sections over a terminal object

For a concrete-category-valued presheaf, a section over a terminal object `X` restricts to
every object. These restrictions are compatible, and the restriction to `X` itself is the
original section.
-/

public section

namespace CategoryTheory.Limits.IsTerminal

variable {C : Type*} [Category* C] {X : C} (hX : IsTerminal X)
  {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA] (P : Cᵒᵖ ⥤ A)

/-- The restriction to `X` of a section over the terminal object `X` is the section itself. -/
lemma map_from_self_op_apply (s : ToType (P.obj (.op X))) : P.map (hX.from X).op s = s := by
  rw [hX.from_self, op_id, Functor.map_id_apply]

/-- The restrictions of a section over a terminal object are compatible. -/
lemma map_op_map_from_op_apply {Y Z : C} (p : Z ⟶ Y) (s : ToType (P.obj (.op X))) :
    P.map p.op (P.map (hX.from Y).op s) = P.map (hX.from Z).op s := by
  rw [← Functor.map_comp_apply, ← op_comp, hX.hom_ext (p ≫ hX.from Y) (hX.from Z)]

end CategoryTheory.Limits.IsTerminal
