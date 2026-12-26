/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Transports between monoid objects

The underlying morphism of an `eqToHom` between monoid objects is an `eqToHom`. The case of
commutative monoid objects is `TauCeti.commMon_eqToHom_hom_hom`.

## Main declarations

* `CategoryTheory.Mon.eqToHom_hom`: the underlying morphism of a transport.
-/

public section

universe v u

namespace CategoryTheory.Mon

/-- The underlying morphism of a transport along an equality of monoid objects is the transport
along the induced equality of underlying objects. -/
@[simp]
theorem eqToHom_hom {C : Type u} [Category.{v} C] [MonoidalCategory C] {M N : Mon C} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg Mon.X h) := by
  subst h
  rfl

end CategoryTheory.Mon
