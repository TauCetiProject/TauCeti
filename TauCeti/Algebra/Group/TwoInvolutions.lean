/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj

/-!
# Conjugation identities for two involutions

* `TauCeti.involutions_mul_conj`: the first involution inverts the product by conjugation.
* `TauCeti.involutions_mul_zpow_conj`: conjugating the first involution by the inverse of an
  integer power of the product gives the first involution times the square of that power.
  This follows from `conj_zpow` and `zpow_add` in the group of units.
-/

public section

namespace TauCeti

/-- If `a * a = 1` and `b * b = 1`, conjugating `a * b` by `a` gives its inverse. -/
theorem involutions_mul_conj {M : Type*} [DivisionMonoid M] {a b : M}
    (ha : a * a = 1) (hb : b * b = 1) :
    a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
  simp only [mul_inv_rev, inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right ha,
    ← mul_assoc, ha, one_mul]

/-- If `a * a = 1` and `b * b = 1`, conjugating `a` by the inverse of `(a * b) ^ j` gives
`a * (a * b) ^ (2 * j)` for every integer `j`. -/
theorem involutions_mul_zpow_conj {M : Type*} [DivisionMonoid M] {a b : M}
    (ha : a * a = 1) (hb : b * b = 1) (j : ℤ) :
    (a * b) ^ (-j) * a * (a * b) ^ j = a * (a * b) ^ (2 * j) := by
  let u : Mˣ := ⟨a, a, ha, ha⟩
  let v : Mˣ := ⟨b, b, hb, hb⟩
  have hu : u * u = 1 := Units.ext ha
  have hv : v * v = 1 := Units.ext hb
  have hconj : u * (u * v) ^ j * u⁻¹ = (u * v) ^ (-j) := by
    rw [← conj_zpow, involutions_mul_conj hu hv, inv_zpow, zpow_neg]
  have hmove : (u * v) ^ (-j) * u = u * (u * v) ^ j := by
    rw [← hconj, inv_mul_cancel_right]
  have h : (u * v) ^ (-j) * u * (u * v) ^ j = u * (u * v) ^ (2 * j) := by
    rw [hmove, mul_assoc, Int.two_mul, zpow_add]
  simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using congrArg Units.val h

end TauCeti
