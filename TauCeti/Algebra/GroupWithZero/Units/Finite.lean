/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Powers in a finite group with zero

In a finite group with zero `G₀`, for instance a finite field, every element is fixed by the
`Nat.card G₀`-th power map. The nonzero elements are the units, one fewer than the elements
(`Nat.card_eq_card_units_add_one`), and by Lagrange's theorem (`pow_card_eq_one'`) each unit
`u` has `u ^ Nat.card G₀ˣ = 1`; multiplying once more by `u` gives `u ^ Nat.card G₀ = u`.

Mathlib states this for finite fields as `FiniteField.pow_card`, with the order written as
`Fintype.card`. The form here, with `Nat.card` and only `[Finite G₀]`, is the one in which an
equation such as `Nat.card K = q ^ 2` is rewritten.

So a monoid homomorphism out of `G₀`, for instance the inclusion of a finite field in a larger
field, sends each unit to a `(Nat.card G₀ - 1)`-th root of unity.

## Main results

* `TauCeti.pow_natCard`: in a finite group with zero, `a ^ Nat.card G₀ = a`, and
  `TauCeti.map_pow_natCard`: the same for the images under a monoid homomorphism, for instance
  the images in `K` of the elements of a finite subfield.
* `TauCeti.pow_left_bijective_of_coprime`: in a group with zero, `x ↦ x ^ n` is bijective when
  `n ≠ 0` and `(Nat.card G₀ - 1).Coprime n`.
* `TauCeti.pow_three_bijective_of_card_mod_three_eq_two`: cubing is bijective when
  `Nat.card G₀ ≡ 2 (mod 3)`.
* `Units.orderOf_dvd_card_sub_one`: the order of a unit of a finite group with zero
  divides `Fintype.card G₀ - 1`.
* `Units.one_le_card_sub_one_div_orderOf`: in a finite group with zero, the quotient
  `(Fintype.card G₀ - 1) / orderOf u` is positive.
* `Units.map_val_pow_natCard_sub_one_eq_one`: `f u ^ (Nat.card G₀ - 1) = 1` for a unit `u` of `G₀`
  and a monoid homomorphism `f`.
-/

public section

namespace TauCeti

/-- In a finite group with zero `G₀`, for instance a finite field, every element is fixed by the
`Nat.card G₀`-th power map. This is Mathlib's `FiniteField.pow_card` with the order written as
`Nat.card G₀` and only `[Finite G₀]` assumed; it is proved from Lagrange's theorem
`pow_card_eq_one'` on the units. -/
@[simp]
theorem pow_natCard {G₀ : Type*} [GroupWithZero G₀] [Finite G₀] (a : G₀) :
    a ^ Nat.card G₀ = a := by
  obtain rfl | ha := eq_or_ne a 0
  · exact zero_pow Nat.card_pos.ne'
  have h := congrArg Units.val (pow_card_eq_one' (x := Units.mk0 a ha))
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h
  rw [Nat.card_eq_card_units_add_one, pow_succ, h, one_mul]

/-- The image of an element of a finite group with zero `G₀` under a monoid homomorphism is fixed
by the `Nat.card G₀`-th power map. For `G₀ = k₀` a finite field and `f = algebraMap k₀ K`, this
says that the elements of `k₀` satisfy `a ^ Nat.card k₀ = a` in `K`. -/
@[simp]
theorem map_pow_natCard {G₀ M F : Type*} [GroupWithZero G₀] [Finite G₀] [Monoid M]
    [FunLike F G₀ M] [MonoidHomClass F G₀ M] (f : F) (a : G₀) : f a ^ Nat.card G₀ = f a := by
  rw [← map_pow, pow_natCard]

/-- In a group with zero `G₀`, for instance a finite field, `x ↦ x ^ n` is bijective when
`n ≠ 0` is coprime to `Nat.card G₀ - 1`, the order of the unit group if `G₀` is finite. If `G₀`
is infinite, then `Nat.card G₀ = 0` and the coprimality forces `n = 1`. -/
theorem pow_left_bijective_of_coprime {G₀ : Type*} [GroupWithZero G₀] {n : ℕ} (hn0 : n ≠ 0)
    (hn : (Nat.card G₀ - 1).Coprime n) : Function.Bijective (fun x : G₀ ↦ x ^ n) := by
  rcases finite_or_infinite G₀ with hfin | hinf
  swap
  · rw [Nat.card_eq_zero_of_infinite, Nat.zero_sub, Nat.coprime_zero_left] at hn
    subst hn
    simp only [pow_one]
    exact Function.bijective_id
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

/-- In a group with zero `G₀` with `Nat.card G₀ ≡ 2 (mod 3)`, for instance a finite field,
cubing is a bijection. -/
theorem pow_three_bijective_of_card_mod_three_eq_two {G₀ : Type*} [GroupWithZero G₀]
    (hq : Nat.card G₀ % 3 = 2) : Function.Bijective (fun x : G₀ ↦ x ^ 3) := by
  refine pow_left_bijective_of_coprime three_ne_zero ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega

end TauCeti

namespace Units

/-- In a finite group with zero `G₀`, for instance a finite division ring, the order of a unit
divides `Fintype.card G₀ - 1`, the number of units. This generalizes Mathlib's
`ZMod.orderOf_units_dvd_card_sub_one`. -/
theorem orderOf_dvd_card_sub_one {G₀ : Type*} [GroupWithZero G₀] [Fintype G₀]
    (u : G₀ˣ) : orderOf u ∣ Fintype.card G₀ - 1 := by
  classical
  rw [← Fintype.card_units]
  exact orderOf_dvd_card

/-- In a finite group with zero `G₀`, for instance a finite division ring, the order of a
unit is at most the number `Fintype.card G₀ - 1` of units, so their quotient is positive. -/
theorem one_le_card_sub_one_div_orderOf {G₀ : Type*} [GroupWithZero G₀] [Fintype G₀] (u : G₀ˣ) :
    1 ≤ (Fintype.card G₀ - 1) / orderOf u :=
  Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card)
    (orderOf_dvd_card_sub_one u)) (orderOf_pos u)

/-- A monoid homomorphism `f` out of a group with zero `G₀`, for instance a finite field, sends the
units of `G₀` to `(|G₀| - 1)`-th roots of unity. If `G₀` is infinite, the exponent is `0`. -/
theorem map_val_pow_natCard_sub_one_eq_one {G₀ M F : Type*} [GroupWithZero G₀] [Monoid M]
    [FunLike F G₀ M] [MonoidHomClass F G₀ M] (f : F) (u : G₀ˣ) :
    f u ^ (Nat.card G₀ - 1) = 1 := by
  rw [← map_pow, ← val_pow_eq_pow_val, ← Nat.card_units, pow_card_eq_one', val_one, map_one]

end Units
