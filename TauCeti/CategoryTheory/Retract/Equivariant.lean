/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract

/-!
# Equivariant retracts

An `EquivariantRetract` is a categorical `Retract` whose inclusion and projection
intertwine two indexed families of endomorphisms. `EquivariantRetract.id` uses
`Retract.refl` to give an equivariant retract for any such family.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C] {ι : Type*} {X Y : C}

/-- A `Retract X Y` whose inclusion and projection intertwine the operators `a j` and `b j`
for every index `j`. No algebraic laws on the families are required. -/
structure EquivariantRetract (a : ι → (X ⟶ X)) (b : ι → (Y ⟶ Y)) where
  /-- Discard the equivariance equations to obtain the underlying `Retract`. -/
  forget : Retract X Y
  /-- The inclusion intertwines each pair of operators. -/
  i_comm (j : ι) : a j ≫ forget.i = forget.i ≫ b j
  /-- The projection intertwines each pair of operators. -/
  r_comm (j : ι) : b j ≫ forget.r = forget.r ≫ a j

/-- The identity inclusion and projection give an `EquivariantRetract` for `a`. -/
def EquivariantRetract.id (a : ι → (X ⟶ X)) : EquivariantRetract a a where
  forget := Retract.refl X
  i_comm j := (Category.comp_id (a j)).trans (Category.id_comp (a j)).symm
  r_comm j := (Category.comp_id (a j)).trans (Category.id_comp (a j)).symm

/-- Forgetting `EquivariantRetract.id` yields the reflexive categorical retract. -/
@[simp]
theorem EquivariantRetract.forget_id (a : ι → (X ⟶ X)) :
    (EquivariantRetract.id a).forget = Retract.refl X := by
  rfl

end CategoryTheory
