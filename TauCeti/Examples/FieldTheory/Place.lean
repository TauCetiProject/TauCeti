/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.FieldTheory.Place.HeightOneSpectrum
public import TauCeti.FieldTheory.Place.Rat

/-!
# Tests of the places of a field

* On `ℚ`, `|·| ^ (1/2)` is an absolute value and defines the same place as `|·|`, while `|·| ^ 2`
  is not an absolute value: `|1 + 1| ^ 2 = 4 > |1| ^ 2 + |1| ^ 2`.
* The real place of `ℚ` is archimedean and the `2`-adic place is not.
* The `2`-adic and `3`-adic places of `ℚ` differ: `|2|_2 = 1/2 < 1` and `|2|_3 = 1`.
* The finite field `ZMod 3` has no places.
* The place of a height one prime of `ℤ` containing the prime number `p` is the `p`-adic place of
  `ℚ`, and the real place of `ℚ` is the place of no height one prime of `ℤ`.
-/

public section

open TauCeti.Field TauCeti.Field.Place

namespace TauCeti.Examples.FieldPlace

/-- **Check.** On `ℚ`, the square root `|·| ^ (1/2)` of the real absolute value is an absolute
value, and it defines the real place. -/
example : Place.mk (Rat.AbsoluteValue.real.rpow (t := 1 / 2) (by norm_num)
      (Rat.AbsoluteValue.real.rpow_add_le_of_le_one (by norm_num) (by norm_num)))
      ((Rat.AbsoluteValue.real.isEquiv_rpow _ _).isNontrivial
        Rat.AbsoluteValue.IsStandard.real.isNontrivial) = realPlace :=
  (Place.mk_rpow _ _ _ _).trans mk_real

/-- **Check.** The square of the real absolute value of `ℚ` fails the triangle inequality, so a
place does not contain every positive power of its members. -/
example : ¬ ∀ x y : ℚ, Rat.AbsoluteValue.real (x + y) ^ (2 : ℝ) ≤
    Rat.AbsoluteValue.real x ^ (2 : ℝ) + Rat.AbsoluteValue.real y ^ (2 : ℝ) := fun h ↦ by
  have := h 1 1
  norm_num at this

/-- **Check.** The real place of `ℚ` is archimedean. -/
example : realPlace.IsArchimedean :=
  isArchimedean_realPlace

/-- **Check.** The `2`-adic place of `ℚ` is not archimedean. -/
example : ¬ (padicPlace 2).IsArchimedean :=
  not_isArchimedean_padicPlace 2

/-- **Check.** The `2`-adic and `3`-adic places of `ℚ` differ: `|2|_2 = 1/2 < 1` while
`|2|_3 = 1`. -/
example : padicPlace 2 ≠ padicPlace 3 := by
  simp

/-- **Check.** The finite field `ZMod 3` has no places. -/
example : IsEmpty (Place (ZMod 3)) :=
  Place.isEmpty_of_finite

/-- **Check.** The place of `ℚ` attached to a height one prime of `ℤ` that contains the prime
number `p` is the `p`-adic place: it is less than `1` at `p`. -/
example (p : ℕ) [Fact p.Prime] (v : IsDedekindDomain.HeightOneSpectrum ℤ)
    (hv : (p : ℤ) ∈ v.asIdeal) : v.fieldPlace ℚ = padicPlace p :=
  rep_prime_lt_one_iff.mp (by simpa using (v.rep_fieldPlace_algebraMap_lt_one_iff ℚ).mpr hv)

/-- **Check.** The real place of `ℚ` is not the place of a height one prime of `ℤ`: it is
archimedean. -/
example : realPlace ∉ Set.range
    (IsDedekindDomain.HeightOneSpectrum.fieldPlace ℚ :
      IsDedekindDomain.HeightOneSpectrum ℤ → Place ℚ) := by
  rintro ⟨v, hv⟩
  exact v.not_isArchimedean_fieldPlace ℚ (hv ▸ isArchimedean_realPlace)

end TauCeti.Examples.FieldPlace
