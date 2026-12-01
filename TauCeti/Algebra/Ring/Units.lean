/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic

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
If the commutator of `p` with a unit `u` is `u`, then that of `p` with `u⁻¹` is `-u⁻¹`.
In a semiring, if `q` is a two-sided inverse of `p` and `n₁ q n₂ = 0`, then
`(p + n₁) q (p + n₂) = p + n₁ + n₂`: this splits an invertible matrix over a unitization of a
product into its two factors.

## Main results

* `TauCeti.isUnit_one_sub_mul_comm`: `IsUnit (1 - a * b) ↔ IsUnit (1 - b * a)`.
* `TauCeti.isUnit_one_add_mul_comm`: `IsUnit (1 + a * b) ↔ IsUnit (1 + b * a)`.
* `Units.ne_neg_self_of_two_ne_zero`: when `2 ≠ 0` in a ring, no unit equals its negative.
* `Units.val_sub_val_inv_ne_zero`: in a ring without zero divisors, a unit `u ≠ ±1` satisfies
  `u - u⁻¹ ≠ 0`.
* `Units.val_mul_val_add_val_inv`: for any unit `q` in a ring, `q * (q + q⁻¹) = 1 + q ^ 2`.
* `Units.val_inv_mul_eq_val_add_val_inv`: if `u = 1 + q ^ 2`, then `q⁻¹ * u = q + q⁻¹`.
* `Units.mul_sub_val_inv_mul_one_sub`: for a unit `q`,
  `q * (q * η - q⁻¹ * (1 - η)) = (1 + q ^ 2) * η - 1`.
* `Units.val_inv_add_val_neg_mul_inv_eq_one`: if `r + s = 1` for units, then
  `r⁻¹ + (-(s r⁻¹)) = 1`.
* `Units.mul_inv_eq_inv_mul_sub_inv`: if `[p, u] = u` for a unit `u`, then `[p, u⁻¹] = -u⁻¹`.
* `TauCeti.add_mul_mul_add_of_mul_eq_one`: if `p q = q p = 1` and `n₁ q n₂ = 0`, then
  `(p + n₁) q (p + n₂) = p + n₁ + n₂`.
-/

public section

namespace TauCeti

/-- If `q` is a two-sided inverse of `p` and `n₁ q n₂ = 0`, then
`(p + n₁) q (p + n₂) = p + n₁ + n₂`. -/
theorem add_mul_mul_add_of_mul_eq_one {α : Type*} [Semiring α] {p q n₁ n₂ : α}
    (hpq : p * q = 1) (hqp : q * p = 1) (hn : n₁ * q * n₂ = 0) :
    (p + n₁) * q * (p + n₂) = p + n₁ + n₂ := by
  rw [add_mul, hpq, add_mul, one_mul, mul_add, hn, mul_assoc, hqp, mul_one, add_zero]
  abel

variable {R : Type*} [Ring R]

/-- `1 - a * b` is a unit exactly when `1 - b * a` is.

This is `spectrum.unit_mem_mul_comm` over the base ring `ℤ`, at the unit `1`. -/
theorem isUnit_one_sub_mul_comm {a b : R} : IsUnit (1 - a * b) ↔ IsUnit (1 - b * a) := by
  have h := spectrum.unit_mem_mul_comm (R := ℤ) (a := a) (b := b) (r := 1)
  simpa only [spectrum.mem_iff, Units.val_one, map_one, not_iff_not] using h

/-- `1 + a * b` is a unit exactly when `1 + b * a` is. -/
theorem isUnit_one_add_mul_comm {a b : R} : IsUnit (1 + a * b) ↔ IsUnit (1 + b * a) := by
  simpa only [neg_mul, mul_neg, sub_neg_eq_add] using isUnit_one_sub_mul_comm (a := -a) (b := b)

end TauCeti

namespace Units

variable {R : Type*} [Ring R]

/-- For any unit `q` in a ring, `q * (q + q⁻¹) = 1 + q ^ 2`. -/
theorem val_mul_val_add_val_inv (q : Rˣ) :
    (q : R) * ((q : R) + ↑q⁻¹) = 1 + (q : R) ^ 2 := by
  rw [mul_add, q.mul_inv, sq, add_comm]

/-- If `u = 1 + q ^ 2` for units `q` and `u`, then `q⁻¹ * u = q + q⁻¹`. -/
theorem val_inv_mul_eq_val_add_val_inv {q u : Rˣ} (hu : (u : R) = 1 + (q : R) ^ 2) :
    ((q⁻¹ * u : Rˣ) : R) = (q : R) + ↑q⁻¹ := by
  rw [Units.val_mul, hu, ← q.val_mul_val_add_val_inv, ← mul_assoc, q.inv_mul, one_mul]

/-- Converting a projection parameter `η` to the scaled Markov parameter `q * z`:
`q * (q * η - q⁻¹ * (1 - η)) = (1 + q ^ 2) * η - 1`. -/
theorem mul_sub_val_inv_mul_one_sub (q : Rˣ) (η : R) :
    (q : R) * ((q : R) * η - ↑q⁻¹ * (1 - η)) = (1 + (q : R) ^ 2) * η - 1 := by
  rw [mul_sub, ← mul_assoc, ← sq, ← mul_assoc, Units.mul_inv, one_mul, add_mul, one_mul]; abel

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
