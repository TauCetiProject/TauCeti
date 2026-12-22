/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra

/-!
# Ring homomorphisms between semirings of different characteristic

A division ring of characteristic zero has no ring homomorphism to a nontrivial semiring of positive
characteristic. Such a homomorphism would be injective, so that the target would have characteristic
zero.

## Main results

* `TauCeti.isEmpty_ringHom_of_charZero_of_charP`: there is no such homomorphism.
-/

public section

/-- There is no ring homomorphism from a division ring of characteristic zero to a nontrivial
semiring of positive characteristic. -/
theorem TauCeti.isEmpty_ringHom_of_charZero_of_charP (F K : Type*) [DivisionRing F] [CharZero F]
    [NonAssocSemiring K] [Nontrivial K] (p : ℕ) [CharP K p] (hp : p ≠ 0) : IsEmpty (F →+* K) :=
  ⟨fun g => have := charZero_of_injective_ringHom g.injective
    Nat.cast_ne_zero.2 hp (CharP.cast_eq_zero K p)⟩
