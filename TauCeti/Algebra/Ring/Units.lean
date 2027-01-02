/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# `1 + a * b` is a unit exactly when `1 + b * a` is

In a ring, possibly noncommutative, the two products `a * b` and `b * a` are generally unrelated,
but `1 + a * b` and `1 + b * a` are invertible together. This is the elementwise shadow of the
fact that `a * b` and `b * a` have the same spectrum away from `0`, and it is the mechanism behind
the left-right symmetry of the Jacobson radical.

Mathlib records the spectral statement as `spectrum.unit_mem_mul_comm`. The elementwise form is
that statement for the base ring `ℤ`, read at the unit `1`, and that is how it is obtained here.

The file also records that a unit `u` differs from `-u` as soon as `2 ≠ 0`, since `u = -u` makes
`2 * u = 0` and `u` can be cancelled, and that, in a ring without zero divisors, a unit `u` other
than `±1` is not its own inverse in the form `u - u⁻¹ ≠ 0`, as used for quantum integers at
`δ = u + u⁻¹`.
It finally records that a pair of units `r + s = 1` gives the pair `r⁻¹ + (-(s r⁻¹)) = 1`, the
step reducing the Steinberg relation for the tame symbol from negative to positive order.
If the commutator of `p` with a unit `u` is `u`, then that of `p` with `u⁻¹` is `-u⁻¹`; this is
also stated with a further factor on the right, to move `p` past `u⁻¹` inside a product.
Cancelling a nonzero factor `x` in `(u x) S = -(c x)`, with `u` and `c` units, shows that `S` is
a unit, as used for the Eisenstein presentation of a totally ramified extension.

## Main results

* `IsDedekindFiniteMonoid.of_subsingleton_units`: a ring whose only unit is `1` is Dedekind-finite.
* `TauCeti.isUnit_of_mul_self_eq_neg_one`: a square root of `-1` is a unit.
* `TauCeti.isUnit_one_sub_mul_comm`: `IsUnit (1 - a * b) ↔ IsUnit (1 - b * a)`.
* `TauCeti.isUnit_one_add_mul_comm`: `IsUnit (1 + a * b) ↔ IsUnit (1 + b * a)`.
* `TauCeti.isUnit_of_mul_eq_neg_mul`: in a commutative ring without zero divisors, `(u x) S =
  -(c x)` with `u`, `c` units and `x ≠ 0` makes `S` a unit.
* `Units.ne_neg_self_of_two_ne_zero`: when `2 ≠ 0` in a ring, no unit equals its negative.
* `Units.val_sub_val_inv_ne_zero`: in a ring without zero divisors, a unit `u ≠ ±1` satisfies
  `u - u⁻¹ ≠ 0`.
* `Units.val_mul_val_add_val_inv`: for any unit `q` in a semiring, `q * (q + q⁻¹) = 1 + q ^ 2`.
* `Units.add_val_inv_div_add_val_inv`: for a unit `q` of a field,
  `(z + q⁻¹) / (q + q⁻¹) = (1 + q * z) / (1 + q ^ 2)`.
* `Units.val_mul_val_sub_val_inv`: for any unit `q` in a ring, `q * (q - q⁻¹) = q ^ 2 - 1`.
* `Units.val_inv_mul_eq_val_add_val_inv`: if `u = 1 + q ^ 2`, then `q⁻¹ * u = q + q⁻¹`.
* `Units.val_inv_add_val_neg_mul_inv_eq_one`: if `r + s = 1` for units, then
  `r⁻¹ + (-(s r⁻¹)) = 1`.
* `Units.mul_inv_eq_inv_mul_sub_inv`: if `[p, u] = u` for a unit `u`, then `[p, u⁻¹] = -u⁻¹`.
* `Units.mul_inv_mul_eq_inv_mul_mul_sub_inv_mul`: the same relation multiplied by `x` on the right,
  `p * (u⁻¹ * x) = u⁻¹ * (p * x) - u⁻¹ * x`.
* `Units.dvd_val_inv_sub_one_iff`: `a ∣ u⁻¹ - 1 ↔ a ∣ u - 1` for a unit `u`.
-/

public section

/-- A ring whose only unit is `1` is Dedekind-finite: if `a * b = 1`, then `(1 - b * a) * a` has
square zero, and so it is zero, because adding `1` to it gives a unit. This is not an instance, to
keep the search for Dedekind-finiteness from looking for a proof that there is only one unit. -/
theorem IsDedekindFiniteMonoid.of_subsingleton_units (R : Type*) [Ring R] [Subsingleton Rˣ] :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {a b} hab := by
    have h : a * (1 - b * a) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
    have hx : IsNilpotent ((1 - b * a) * a) :=
      ⟨2, by rw [pow_two, mul_assoc, ← mul_assoc a, h, zero_mul, mul_zero]⟩
    have h₀ : (1 - b * a) * a = 0 := by simpa using hx.isUnit_one_add.eq_one
    rw [sub_mul, one_mul, sub_eq_zero] at h₀
    calc b * a = b * a * (a * b) := by rw [hab, mul_one]
      _ = a * b := by rw [← mul_assoc, ← h₀]
      _ = 1 := hab

/-- In a monoid with distributive negation, both `1` and `-1` are units. -/
theorem IsUnit.of_eq_one_or_eq_neg_one {M : Type*} [Monoid M] [HasDistribNeg M] {a : M}
    (h : a = 1 ∨ a = -1) : IsUnit a :=
  h.elim (· ▸ isUnit_one) (· ▸ isUnit_neg_one)

namespace TauCeti

/-- A square root of `-1` is a unit. -/
lemma isUnit_of_mul_self_eq_neg_one {M : Type*} [Monoid M] [HasDistribNeg M] {x : M}
    (hx : x * x = -1) : IsUnit x :=
  isUnit_mul_self_iff.mp (hx.symm ▸ isUnit_neg_one)

variable {R : Type*} [Ring R]

/-- `1 - a * b` is a unit exactly when `1 - b * a` is.

This is `spectrum.unit_mem_mul_comm` over the base ring `ℤ`, at the unit `1`. -/
theorem isUnit_one_sub_mul_comm {a b : R} : IsUnit (1 - a * b) ↔ IsUnit (1 - b * a) := by
  have h := spectrum.unit_mem_mul_comm (R := ℤ) (a := a) (b := b) (r := 1)
  simpa only [spectrum.mem_iff, Units.val_one, map_one, not_iff_not] using h

/-- `1 + a * b` is a unit exactly when `1 + b * a` is. -/
theorem isUnit_one_add_mul_comm {a b : R} : IsUnit (1 + a * b) ↔ IsUnit (1 + b * a) := by
  simpa only [neg_mul, mul_neg, sub_neg_eq_add] using isUnit_one_sub_mul_comm (a := -a) (b := b)

/-- In a commutative ring without zero divisors, if `a = u x` for a unit `u` and a nonzero `x`,
then `a S = -(c x)` with `c` a unit makes `S` a unit: cancelling `x` gives `u S = -c`. -/
theorem isUnit_of_mul_eq_neg_mul {M : Type*} [CommRing M] [NoZeroDivisors M] {x a S c : M}
    (hx : x ≠ 0) (u : Mˣ) (hu : a = u * x) (hc : IsUnit c) (h : a * S = -(c * x)) : IsUnit S := by
  subst hu
  have h1 : (u : M) * S = -c := mul_right_cancel₀ hx (by rw [neg_mul, ← h]; ring)
  exact isUnit_of_mul_isUnit_right (h1 ▸ hc.neg)

end TauCeti

namespace Units

/-- For any unit `q` in a semiring, `q * (q + q⁻¹) = 1 + q ^ 2`. -/
theorem val_mul_val_add_val_inv {R : Type*} [Semiring R] (q : Rˣ) :
    (q : R) * ((q : R) + ↑q⁻¹) = 1 + (q : R) ^ 2 := by
  rw [mul_add, q.mul_inv, sq, add_comm]

variable {R : Type*} [Ring R]

/-- For a unit `q` of a field,
`(z + q⁻¹) / (q + q⁻¹) = (1 + q * z) / (1 + q ^ 2)`. -/
theorem add_val_inv_div_add_val_inv {K : Type*} [Field K] (q : Kˣ) (z : K) :
    (z + ↑q⁻¹) / ((q : K) + ↑q⁻¹) = (1 + q * z) / (1 + (q : K) ^ 2) := by
  rw [← q.val_mul_val_add_val_inv, ← mul_div_mul_left _ _ q.ne_zero,
    mul_add, q.mul_inv, add_comm]

/-- For any unit `q` in a ring, `q * (q - q⁻¹) = q ^ 2 - 1`. -/
theorem val_mul_val_sub_val_inv (q : Rˣ) :
    (q : R) * ((q : R) - ↑q⁻¹) = (q : R) ^ 2 - 1 := by
  rw [mul_sub, q.mul_inv, sq]

/-- If `u = 1 + q ^ 2` for units `q` and `u`, then `q⁻¹ * u = q + q⁻¹`. -/
theorem val_inv_mul_eq_val_add_val_inv {q u : Rˣ} (hu : (u : R) = 1 + (q : R) ^ 2) :
    ((q⁻¹ * u : Rˣ) : R) = (q : R) + ↑q⁻¹ := by
  rw [Units.val_mul, hu, ← q.val_mul_val_add_val_inv, ← mul_assoc, q.inv_mul, one_mul]

/-- If `r + s = 1` for units `r` and `s`, then `r⁻¹ + (-(s r⁻¹)) = 1`. This trades a pair adding
up to one for another such pair whose first entry is `r⁻¹`, as in the Steinberg relation. -/
theorem val_inv_add_val_neg_mul_inv_eq_one {r s : Rˣ} (h : (r : R) + s = 1) :
    ((r⁻¹ : Rˣ) : R) + ((-(s * r⁻¹) : Rˣ) : R) = 1 := by
  rw [Units.val_neg, Units.val_mul, ← sub_eq_add_neg, ← one_sub_mul, ← eq_sub_of_add_eq h,
    Units.mul_inv]

/-- If `p u = u p + u`, that is `[p, u] = u`, then `p u⁻¹ = u⁻¹ p - u⁻¹`, that is
`[p, u⁻¹] = -u⁻¹`. -/
theorem mul_inv_eq_inv_mul_sub_inv {p : R} {u : Rˣ} (h : p * u = u * p + u) :
    p * ↑u⁻¹ = ↑u⁻¹ * p - ↑u⁻¹ := by
  -- Conjugate `h` by `u⁻¹`.
  have h' := congr(↑u⁻¹ * $h * ↑u⁻¹)
  simp only [mul_add, add_mul, mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] at h'
  rw [h', add_sub_cancel_right]

/-- If `p u = u p + u`, that is `[p, u] = u`, then `p (u⁻¹ x) = u⁻¹ (p x) - u⁻¹ x` for every `x`:
the form of `Units.mul_inv_eq_inv_mul_sub_inv` for products associated to the right. -/
theorem mul_inv_mul_eq_inv_mul_mul_sub_inv_mul {p : R} {u : Rˣ} (h : p * u = u * p + u) (x : R) :
    p * (↑u⁻¹ * x) = ↑u⁻¹ * (p * x) - ↑u⁻¹ * x := by
  rw [← mul_assoc, mul_inv_eq_inv_mul_sub_inv h, sub_mul, mul_assoc]

/-- A unit is congruent to `1` modulo `a` exactly when its inverse is: `u⁻¹ - 1` is `u - 1` times
the unit `-u⁻¹`. -/
theorem dvd_val_inv_sub_one_iff {a : R} {u : Rˣ} : a ∣ (↑u⁻¹ : R) - 1 ↔ a ∣ (u : R) - 1 := by
  have h : (↑u⁻¹ : R) - 1 = -(((u : R) - 1) * ↑u⁻¹) := by
    rw [sub_mul, u.mul_inv, one_mul, neg_sub]
  rw [h, dvd_neg, Units.dvd_mul_right]

/-- When `2 ≠ 0` in a ring, no unit equals its negative: `u = -u` would give `2 * u = 0`. -/
theorem ne_neg_self_of_two_ne_zero (h : (2 : R) ≠ 0) (u : Rˣ) : u ≠ -u := by
  intro hu
  apply h
  simpa [Units.ext_iff, eq_neg_iff_add_eq_zero, ← two_mul] using hu

variable [NoZeroDivisors R]

/-- In a ring without zero divisors, a unit `u ≠ ±1` satisfies `u - u⁻¹ ≠ 0`. -/
theorem val_sub_val_inv_ne_zero {u : Rˣ} (hu₁ : u ≠ 1) (hu₂ : u ≠ -1) :
    (u : R) - ↑u⁻¹ ≠ 0 := fun h ↦
  ((inv_eq_self_iff u).1 (Units.ext (sub_eq_zero.1 h).symm)).elim hu₁ hu₂

end Units
