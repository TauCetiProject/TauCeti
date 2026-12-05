/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Group-valued Yoneda maps

Restriction of points of a group object is precomposition.
-/

public section

namespace CategoryTheory

open scoped Obj

/-- The group-valued Yoneda map restricts points by precomposition. -/
@[simp↓]
theorem yonedaGrpObj_map_apply {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {A B G : C} [GrpObj G] (j : A ⟶ B) (x : B ⟶ G) :
    GrpCat.Hom.hom ((yonedaGrpObj G).map j.op) x = j ≫ x :=
  (rfl)

end CategoryTheory
