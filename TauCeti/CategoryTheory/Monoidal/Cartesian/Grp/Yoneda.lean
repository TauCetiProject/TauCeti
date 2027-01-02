/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Restriction of points of a group object

Let `G` be a group object of a cartesian monoidal category. Mathlib's `yonedaGrpObj G` is the
presheaf of groups of points of `G`. This file evaluates its restriction maps: they act by
precomposition (`CategoryTheory.yonedaGrpObj_map_hom_apply`), as for monoid objects in
`CategoryTheory.yonedaMonObj_map_hom_apply`.
-/

public section

open CategoryTheory MonObj Opposite

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- On points, the group-valued Yoneda restriction acts by precomposition. -/
@[simp↓]
theorem yonedaGrpObj_map_hom_apply (G : C) [GrpObj G] {X Y : Cᵒᵖ} (φ : X ⟶ Y) (x : unop X ⟶ G) :
    ((yonedaGrpObj G).map φ).hom x = φ.unop ≫ x :=
  -- `yonedaGrpObj G` has the restriction maps of `yonedaMonObj G` by definition.
  yonedaMonObj_map_hom_apply G φ x

end CategoryTheory
