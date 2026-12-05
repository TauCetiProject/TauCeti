/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Group

/-!
# The ring automorphism by which a group element acts

A group `G` acting on a semiring `R` by `MulSemiringAction` acts through the ring automorphisms
`MulSemiringAction.toRingEquiv G R g` and through the ring endomorphisms
`MulSemiringAction.toRingHom G R g`. This file records that the two agree as ring homomorphisms.

## Main results

* `TauCeti.MulSemiringAction.toRingHom_toRingEquiv`: the ring automorphism by which `g` acts,
  viewed as a ring homomorphism, is `MulSemiringAction.toRingHom G R g`.
-/

public section

namespace TauCeti.MulSemiringAction

variable (G : Type*) [Group G] (R : Type*) [Semiring R] [MulSemiringAction G R]

/-- The ring automorphism by which `g` acts on `R`, viewed as a ring homomorphism, is the ring
endomorphism by which `g` acts. -/
@[simp]
theorem toRingHom_toRingEquiv (g : G) :
    ((_root_.MulSemiringAction.toRingEquiv G R g : R ≃+* R) : R →+* R) =
      _root_.MulSemiringAction.toRingHom G R g :=
  (rfl)

end TauCeti.MulSemiringAction
