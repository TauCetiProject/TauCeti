/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-!
# Restriction of sections from the base

For a presheaf on a slice category with values in a concrete category, a section over the
terminal object restricts to every object over the base. These sections are compatible with
all morphisms of the slice category.
-/

public section

open Opposite

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {S : C} {A : Type*} [Category* A]
  {FA : A → A → Type*} {CA : A → Type*}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
  (P : (Over S)ᵒᵖ ⥤ A)

/-- Restrict a section over the base to an object of the slice category. -/
noncomputable def fromBase {T : Over S} (g : ToType (P.obj (op (mk (𝟙 S))))) :
    ToType (P.obj (op T)) :=
  P.map (mkIdTerminal.from T).op g

/-- The restriction from the base is the presheaf map of the unique morphism to the base. -/
lemma fromBase_apply {T : Over S} (g : ToType (P.obj (op (mk (𝟙 S))))) :
    fromBase P (T := T) g = P.map (mkIdTerminal.from T).op g := by
  rw [fromBase]

/-- Restricting to the base itself leaves a section unchanged. -/
@[simp]
lemma fromBase_id (g : ToType (P.obj (op (mk (𝟙 S))))) :
    fromBase P (T := mk (𝟙 S)) g = g := by
  rw [fromBase_apply, mkIdTerminal.hom_ext (mkIdTerminal.from (mk (𝟙 S))) (𝟙 _)]
  simp

/-- Restrictions of a section over the base are compatible with all slice morphisms. -/
@[simp]
lemma map_fromBase {T W : Over S} (a : W ⟶ T) (g : ToType (P.obj (op (mk (𝟙 S))))) :
    P.map a.op (fromBase P g) = fromBase P g := by
  rw [fromBase, fromBase, ← Functor.map_comp_apply, ← op_comp]
  rw [mkIdTerminal.hom_ext (a ≫ mkIdTerminal.from T) (mkIdTerminal.from W)]

end CategoryTheory.Over
