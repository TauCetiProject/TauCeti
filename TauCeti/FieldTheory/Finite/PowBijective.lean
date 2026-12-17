/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.GroupTheory.OrderOfElement

/-!
# Bijective power maps on finite groups with zero

On a finite group with zero `G₀`, for example a finite field, the `n`-th power map is a bijection
when `n ≠ 0` is coprime to `|G₀| - 1`, the order of the unit group. For `|G₀| ≡ 2 (mod 3)` this
makes cubing a bijection.

## Main results

* `TauCeti.FiniteField.pow_bijective_of_coprime`: `x ↦ x ^ n` is bijective when `n ≠ 0` and
  `(|G₀| - 1).Coprime n`.
* `TauCeti.FiniteField.pow_three_bijective_of_card_mod_three_eq_two`: cubing is bijective when
  `|G₀| ≡ 2 (mod 3)`.
-/

public section

namespace TauCeti.FiniteField

variable {G₀ : Type*} [GroupWithZero G₀]

/-- On a finite group with zero, `x ↦ x ^ n` is bijective when `n ≠ 0` is coprime to
`|G₀| - 1`. -/
theorem pow_bijective_of_coprime [Finite G₀] {n : ℕ} (hn0 : n ≠ 0)
    (hn : (Nat.card G₀ - 1).Coprime n) : Function.Bijective (fun x : G₀ ↦ x ^ n) := by
  have hu : (Nat.card G₀ˣ).Coprime n := by rwa [Nat.card_units]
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

/-- Cubing is a bijection when the cardinality is two modulo three. -/
theorem pow_three_bijective_of_card_mod_three_eq_two (hq : Nat.card G₀ % 3 = 2) :
    Function.Bijective (fun x : G₀ ↦ x ^ 3) := by
  have : Finite G₀ := Nat.finite_of_card_ne_zero (by omega)
  refine pow_bijective_of_coprime (by norm_num) ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega

end TauCeti.FiniteField
