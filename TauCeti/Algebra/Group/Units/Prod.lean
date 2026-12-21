/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Units.Hom

/-!
# Products and quotients of maps on units

Two monoid maps with common source give a product map on units. When the target is common
and commutative, the quotient of the two images is a monoid homomorphism on pairs of units.
-/

public section

namespace MonoidHom

variable {M N P T : Type*} [Monoid M] [Monoid N] [Monoid P] [CommMonoid T]

/-- The product of two maps on units with a common source. -/
def unitsMapProd (f : M →* N) (g : M →* P) : Mˣ →* Nˣ × Pˣ :=
  (Units.map f).prod (Units.map g)

@[simp] theorem unitsMapProd_apply (f : M →* N) (g : M →* P) (u : Mˣ) :
    unitsMapProd f g u = (Units.map f u, Units.map g u) := (rfl)

/-- The quotient of the images of two units with common commutative target. -/
def unitsDivHom (i : N →* T) (j : P →* T) : Nˣ × Pˣ →* Tˣ :=
  (Units.map i).coprod (Units.map j)⁻¹

@[simp] theorem unitsDivHom_apply (i : N →* T) (j : P →* T) (p : Nˣ × Pˣ) :
    unitsDivHom i j p = Units.map i p.1 / Units.map j p.2 := by
  simp only [unitsDivHom, MonoidHom.coprod_apply, MonoidHom.inv_apply, div_eq_mul_inv]

end MonoidHom
