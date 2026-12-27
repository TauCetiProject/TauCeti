/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Basic facts about Boolean rings

This file records general facts about Boolean rings that Mathlib does not provide.

## Main results

* `TauCeti.BooleanRing.ringChar_dvd_two`: the characteristic of a Boolean ring divides `2`, so
  the coefficients `ZMod 2` act on it through `ZMod.castHom`.
* `TauCeti.BooleanRing.prod_mul_of_mem`: a finite product in a Boolean ring absorbs each of its
  factors.
-/

public section

namespace TauCeti

/-- The characteristic of a Boolean ring divides `2`, as `1 + 1 = 0` in it. -/
theorem BooleanRing.ringChar_dvd_two (R : Type*) [BooleanRing R] : ringChar R ∣ 2 :=
  ringChar.dvd (by rw [Nat.cast_ofNat, ← one_add_one_eq_two, BooleanRing.add_self])

/-- A finite product in a Boolean ring absorbs each of its factors. -/
theorem BooleanRing.prod_mul_of_mem {R ι : Type*} [BooleanRing R] {s : Finset ι} (a : ι → R)
    {j : ι} (hj : j ∈ s) : (∏ k ∈ s, a k) * a j = ∏ k ∈ s, a k := by
  classical
  rw [← Finset.prod_erase_mul s a hj, mul_assoc, BooleanRing.mul_self]

end TauCeti
