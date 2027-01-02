/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Ring.Int.Units

/-!
# The order of the sign character

The signs `ℤˣ = {±1}` map to the units of every ring `R`. This character of `ℤˣ` has order two,
unless `2 = 0` in `R`, when it is trivial.

## Main results

* `Int.orderOf_unitsMap_castRingHom`: the character has order two if `2 ≠ 0`.
-/

public section

/-- If `2 ≠ 0` in the commutative ring `R`, the sign character `ℤˣ →* Rˣ` has order two. -/
theorem Int.orderOf_unitsMap_castRingHom (R : Type*) [CommRing R] [NeZero (2 : R)] :
    orderOf (Units.map (Int.castRingHom R : ℤ →* R)) = 2 := by
  refine orderOf_eq_prime (MonoidHom.ext fun u ↦ ?_) fun h ↦ two_ne_zero (α := R) ?_
  · rw [pow_apply, ← map_pow, Int.units_sq, map_one, one_apply]
  · exact ((Int.unitsMap_castRingHom_eq_one_iff (-1)).1 (DFunLike.congr_fun h (-1))).resolve_left
      (by decide)
