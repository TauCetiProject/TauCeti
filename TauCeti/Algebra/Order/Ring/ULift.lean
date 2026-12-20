/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Order.ULift
import Mathlib.Algebra.Order.Ring.InjSurj

/-!
# Ordered rings in a larger universe

The ring operations and the order of `ULift R` are those of `R`, read through `ULift.down`. Hence
`ULift R` is a strictly ordered semiring if `R` is.
-/

public section

namespace TauCeti

universe u v

/-- `ULift` of a strictly ordered semiring is a strictly ordered semiring, for the order through
`ULift.down`. -/
instance isStrictOrderedRing_ulift (R : Type u) [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] : IsStrictOrderedRing (ULift.{v} R) :=
  Function.Injective.isStrictOrderedRing ULift.down ULift.zero_down ULift.one_down
    (fun _ _ ↦ ULift.add_down) (fun _ _ ↦ ULift.mul_down) ULift.down_le ULift.down_lt

end TauCeti
