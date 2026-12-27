/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Order.ULift

/-!
# The universe lift of an ordered ring

Mathlib orders `ULift R` through `ULift.down`. With this order, the universe lift of an ordered
semiring is an ordered semiring (`ULift.isOrderedRing`), and the universe lift of a strictly
ordered semiring is a strictly ordered semiring (`ULift.isStrictOrderedRing`). Both are pulled back
along the injective map `ULift.down`, which preserves the algebraic operations and the order.

These instances let a statement about ordered rings of one universe be applied to ordered rings of
smaller universes, for example to compare two ordered fields of different universes inside a
common universe.
-/

public section

namespace ULift

universe u v

variable {R : Type u} [Semiring R] [PartialOrder R]

/-- The universe lift of an ordered semiring is an ordered semiring, for the order through
`ULift.down`. -/
instance isOrderedRing [IsOrderedRing R] : IsOrderedRing (ULift.{v} R) :=
  Function.Injective.isOrderedRing down rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) .rfl

/-- The universe lift of a strictly ordered semiring is a strictly ordered semiring, for the order
through `ULift.down`. -/
instance isStrictOrderedRing [IsStrictOrderedRing R] : IsStrictOrderedRing (ULift.{v} R) :=
  Function.Injective.isStrictOrderedRing down rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) .rfl .rfl

end ULift
