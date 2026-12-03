/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract

/-!
# Equivariant retracts

An `EquivariantRetract` models a direct summand stable under a family of endomorphisms:
its inclusion and projection intertwine the operators on the summand and the ambient object.
`EquivariantRetract.refl a` is the identity retract with the family `a` on both sides.
`EquivariantRetract.map` transports equivariant retracts along functors, using `Retract.map`.
For any `Retract`, `Retract.r_comp_i_idempotent` gives the associated idempotent on the ambient
object. For an `EquivariantRetract`, this idempotent commutes with the ambient operators.
-/

public section

open CategoryTheory

/-- The projection followed by the inclusion of a `Retract` is idempotent. -/
theorem CategoryTheory.Retract.r_comp_i_idempotent {C : Type*} [Category* C] {X Y : C}
    (e : Retract X Y) : (e.r ≫ e.i) ≫ (e.r ≫ e.i) = e.r ≫ e.i := by
  simp only [Category.assoc, Retract.retract_assoc]

namespace TauCeti

variable {C : Type*} [Category* C] {ι : Type*} {X Y : C}

/-- A `Retract X Y` whose inclusion and projection intertwine the operators `a j` and `b j`
for every index `j`. No algebraic laws on the families are required. -/
structure EquivariantRetract (a : ι → (X ⟶ X)) (b : ι → (Y ⟶ Y)) extends Retract X Y where
  /-- The inclusion intertwines each pair of operators. -/
  i_comm (j : ι) : a j ≫ i = i ≫ b j
  /-- The projection intertwines each pair of operators. -/
  r_comm (j : ι) : b j ≫ r = r ≫ a j

namespace EquivariantRetract

attribute [reassoc] i_comm r_comm

variable {a : ι → (X ⟶ X)} {b : ι → (Y ⟶ Y)}

/-- Equivariant retracts are determined by their inclusion and projection. -/
@[ext]
theorem ext {e e' : EquivariantRetract a b} (hi : e.i = e'.i) (hr : e.r = e'.r) : e = e' := by
  rcases e with ⟨⟨i, r, h⟩, hi₁, hr₁⟩
  rcases e' with ⟨⟨i', r', h'⟩, hi₂, hr₂⟩
  cases hi
  cases hr
  rfl

/-- The identity inclusion and projection give an `EquivariantRetract` for `a`. -/
def refl (a : ι → (X ⟶ X)) : EquivariantRetract a a where
  toRetract := Retract.refl X
  i_comm j := by simp
  r_comm j := by simp

/-- The underlying retract of `EquivariantRetract.refl` is `Retract.refl`. -/
@[simp]
theorem toRetract_refl (a : ι → (X ⟶ X)) : (refl a).toRetract = Retract.refl X := by rfl

/-- A functor sends an equivariant retract to an equivariant retract for the image operators. -/
def map {D : Type*} [Category* D] (e : EquivariantRetract a b) (F : C ⥤ D) :
    EquivariantRetract (F.map ∘ a) (F.map ∘ b) where
  toRetract := e.toRetract.map F
  i_comm j := by
    simpa only [Function.comp_apply, Retract.map_i, Functor.map_comp] using
      congrArg F.map (e.i_comm j)
  r_comm j := by
    simpa only [Function.comp_apply, Retract.map_r, Functor.map_comp] using
      congrArg F.map (e.r_comm j)

/-- The underlying retract of a mapped equivariant retract is the mapped underlying retract. -/
@[simp]
theorem toRetract_map {D : Type*} [Category* D] (e : EquivariantRetract a b) (F : C ⥤ D) :
    (e.map F).toRetract = e.toRetract.map F := by rfl

/-- The ambient idempotent of an equivariant retract commutes with every ambient operator. -/
@[reassoc]
theorem r_comp_i_comm (e : EquivariantRetract a b) (j : ι) :
    b j ≫ (e.r ≫ e.i) = (e.r ≫ e.i) ≫ b j := by
  rw [← Category.assoc, e.r_comm, Category.assoc, e.i_comm, ← Category.assoc]

end EquivariantRetract

end TauCeti
