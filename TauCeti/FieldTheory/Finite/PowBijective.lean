/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.GroupTheory.OrderOfElement

/-!
# Bijective power maps on finite fields

On a finite field `F`, the `n`-th power map is a bijection when `n ≠ 0` is coprime to
`|F| - 1`, the order of the unit group. For `|F| ≡ 2 (mod 3)` this makes cubing a bijection, and
such a field has characteristic different from three.

## Main results

* `TauCeti.FiniteField.pow_bijective_of_coprime`: `x ↦ x ^ n` is bijective when `n ≠ 0` and
  `(|F| - 1).Coprime n`.
* `TauCeti.FiniteField.pow_three_bijective_of_card_mod_three_eq_two`: cubing is bijective when
  `|F| ≡ 2 (mod 3)`.
* `TauCeti.FiniteField.three_ne_zero_of_card_mod_three_eq_two`: such a field has characteristic
  different from three.
-/

public section

namespace TauCeti.FiniteField

variable {F : Type*} [Field F]

/-- On a finite field, `x ↦ x ^ n` is bijective when `n ≠ 0` is coprime to `|F| - 1`. -/
theorem pow_bijective_of_coprime [Finite F] {n : ℕ} (hn0 : n ≠ 0)
    (hn : (Nat.card F - 1).Coprime n) : Function.Bijective (fun x : F ↦ x ^ n) := by
  have hu : (Nat.card Fˣ).Coprime n := by rwa [Nat.card_units]
  refine Finite.injective_iff_bijective.mp fun x y h ↦ ?_
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hn0] at h
    exact ((pow_eq_zero_iff hn0).mp h.symm).symm
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow hn0] at h
    exact (pow_eq_zero_iff hn0).mp h
  have huv : Units.mk0 x hx = Units.mk0 y hy :=
    hu.pow_left_bijective.injective (Units.ext (by simpa only [Units.val_pow_eq_pow_val,
      Units.val_mk0] using h))
  simpa only [Units.val_mk0] using congrArg Units.val huv

/-- Cubing is a bijection when the field cardinality is two modulo three. -/
theorem pow_three_bijective_of_card_mod_three_eq_two (hq : Nat.card F % 3 = 2) :
    Function.Bijective (fun x : F ↦ x ^ 3) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  refine pow_bijective_of_coprime (by norm_num) ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega

/-- A field whose cardinality is two modulo three has characteristic different from three. -/
theorem three_ne_zero_of_card_mod_three_eq_two (hq : Nat.card F % 3 = 2) :
    (3 : F) ≠ 0 := by
  let : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype F := Fintype.ofFinite F
  have hq' : Fintype.card F % 3 = 2 := by
    simpa only [Nat.card_eq_fintype_card] using hq
  have hcard : Fintype.card F = 3 * (Fintype.card F / 3) + 2 := by omega
  intro h
  have hc := Nat.cast_card_eq_zero F
  rw [hcard, Nat.cast_add, Nat.cast_mul] at hc
  have htwo : (2 : F) = 0 := by
    simpa only [Nat.cast_ofNat, h, zero_mul, zero_add] using hc
  have h32 : (3 : F) = 2 + 1 := by norm_num
  rw [h, htwo, zero_add] at h32
  exact zero_ne_one h32

end TauCeti.FiniteField
