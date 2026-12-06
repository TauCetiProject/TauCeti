/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Ostrowski
public import TauCeti.Analysis.AbsoluteValue.Equivalence
public import TauCeti.NumberTheory.GlobalField.Place.Basic

import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-!
# Tests of the places of a field

* On `ℚ`, `|·| ^ (1/2)` is an absolute value and defines the same place as `|·|`, while `|·| ^ 2`
  is not an absolute value: `|1 + 1| ^ 2 = 4 > |1| ^ 2 + |1| ^ 2`.
* The real place of `ℚ` is archimedean and the `2`-adic place is not.
* The `2`-adic and `3`-adic places of `ℚ` differ: `|2|_2 = 1/2 < 1` and `|2|_3 = 1`.
* The finite field `ZMod 3` has no places.
-/

public section

open TauCeti.Field

namespace TauCeti.Examples.FieldPlace

/-- The real place of `ℚ`. -/
noncomputable def realPlace : Place ℚ :=
  Place.mk Rat.AbsoluteValue.real Rat.AbsoluteValue.IsStandard.real.isNontrivial

/-- The `p`-adic place of `ℚ`. -/
noncomputable def padicPlace (p : ℕ) [Fact p.Prime] : Place ℚ :=
  Place.mk (Rat.AbsoluteValue.padic p) (Rat.AbsoluteValue.IsStandard.padic p).isNontrivial

/-- **Check.** On `ℚ`, the square root `|·| ^ (1/2)` of the real absolute value is an absolute
value, and it defines the real place. -/
example : Place.mk (Rat.AbsoluteValue.real.rpow (t := 1 / 2) (by norm_num)
      (Rat.AbsoluteValue.real.rpow_add_le_of_le_one (by norm_num) (by norm_num)))
      ((Rat.AbsoluteValue.real.isEquiv_rpow _ _).isNontrivial
        Rat.AbsoluteValue.IsStandard.real.isNontrivial) = realPlace :=
  Place.mk_rpow _ _ _ _

/-- **Check.** The square of the real absolute value of `ℚ` fails the triangle inequality, so a
place does not contain every positive power of its members. -/
example : ¬ ∀ x y : ℚ, Rat.AbsoluteValue.real (x + y) ^ (2 : ℝ) ≤
    Rat.AbsoluteValue.real x ^ (2 : ℝ) + Rat.AbsoluteValue.real y ^ (2 : ℝ) := fun h ↦ by
  have := h 1 1
  norm_num at this

/-- **Check.** The real place of `ℚ` is archimedean. -/
example : realPlace.IsArchimedean :=
  Place.isArchimedean_mk_iff.2 Rat.AbsoluteValue.not_isNonarchimedean_real

/-- **Check.** The `2`-adic place of `ℚ` is not archimedean. -/
example : ¬ (padicPlace 2).IsArchimedean :=
  Place.isArchimedean_mk_iff.not.2 <| not_not.2 <|
    AbsoluteValue.isNonarchimedean_of_forall_natCast_le_one fun n ↦ by
      exact_mod_cast Rat.AbsoluteValue.padic_le_one 2 n

/-- **Check.** The `2`-adic and `3`-adic places of `ℚ` differ: `|2|_2 = 1/2 < 1` while
`|2|_3 = 1`. -/
example : padicPlace 2 ≠ padicPlace 3 := by
  intro h
  have h2 : Rat.AbsoluteValue.padic 2 (2 : ℚ) < 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p := 2)
  have h3 : Rat.AbsoluteValue.padic 3 (2 : ℚ) = 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_of_prime_of_ne (p := 3) (q := 2) (by norm_num)
  exact (Place.mk_eq_mk.1 h).lt_one_iff.1 h2 |>.ne h3

/-- **Check.** The finite field `ZMod 3` has no places. -/
example : IsEmpty (Place (ZMod 3)) :=
  Place.isEmpty_of_finite

end TauCeti.Examples.FieldPlace
