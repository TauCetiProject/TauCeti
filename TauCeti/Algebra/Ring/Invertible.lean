/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Invertible
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Invertible elements and `Ring.inverse`

This file collects elementary lemmas on units in semirings, `Ring.inverse` in monoids with zero
and distributive negation, and the images of inverses of numerals under ring homomorphisms:

* `IsUnit.eq_zero_of_add_self_eq_zero`: if `2` is a unit in a semiring, zero is the only element
  that doubles to zero.
* `TauCeti.ringInverse_neg`: `Ring.inverse` commutes with negation.
* `TauCeti.ringInverse_neg_one_pow_mul`: multiplying on the left by `(-1) ^ k` commutes with
  `Ring.inverse`.
* `TauCeti.two_mul_map_invOf_two`: a ring homomorphism sends `⅟2` to a half of `1`.
* `TauCeti.map_invOf_ofNat`: a ring homomorphism sends `⅟n` to `⅟n`, for a numeral `n`.
* `TauCeti.map_inv_ofNat`: a ring homomorphism from a division semiring sends `n⁻¹` to `⅟n`, for a
  numeral `n`.
* `TauCeti.smul_invOf_natCast`: a ring action fixes the inverse of an invertible natural number.
* `Commute.ringInverse_right`: an element commuting with `b` commutes with `Ring.inverse b`.
* `Ring.inverse_one_sub_eq`: the resolvent identity
  `Ring.inverse (1 - x) = 1 + x * Ring.inverse (1 - x)` when `1 - x` is a unit.
-/

public section

/-- If `2` is a unit, only zero doubles to zero. -/
theorem IsUnit.eq_zero_of_add_self_eq_zero {R : Type*} [Semiring R] (h2 : IsUnit (2 : R)) :
    ∀ x : R, x + x = 0 → x = 0 := by
  intro x hx
  exact h2.mul_right_eq_zero.mp (by rwa [two_mul])

namespace TauCeti

variable {R : Type*} [MonoidWithZero R] [HasDistribNeg R]

/-- `Ring.inverse` commutes with negation. -/
@[simp]
theorem ringInverse_neg (a : R) : Ring.inverse (-a) = -Ring.inverse a := by
  by_cases ha : IsUnit a
  · obtain ⟨ia⟩ := ha.nonempty_invertible
    let _ : Invertible (-a) := invertibleNeg a
    rw [Ring.inverse_invertible, Ring.inverse_invertible, invOf_neg]
  · rw [Ring.inverse_non_unit _ (mt (IsUnit.neg_iff a).mp ha), Ring.inverse_non_unit _ ha,
      neg_zero]

/-- Multiplying on the left by `(-1) ^ k` commutes with `Ring.inverse`. -/
@[simp]
theorem ringInverse_neg_one_pow_mul (k : ℕ) (a : R) :
    Ring.inverse ((-1 : R) ^ k * a) = (-1 : R) ^ k * Ring.inverse a := by
  rcases neg_one_pow_eq_or R k with h | h <;> simp [h]

end TauCeti

namespace TauCeti

/-- A ring homomorphism sends `⅟2` to a half of `1`: `2 * f ⅟2 = 1`. -/
theorem two_mul_map_invOf_two {R S F : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [Invertible (2 : R)] [FunLike F R S] [RingHomClass F R S] (f : F) : 2 * f ⅟2 = 1 := by
  rw [← map_ofNat f 2, ← map_mul, mul_invOf_self, map_one]

/-- A ring homomorphism sends the inverse `⅟n` of a numeral `n` to `⅟n`. This is not a `simp` lemma:
for the homomorphism `HahnSeries.C` it would loop with the `simp` lemma `HahnSeries.invOf_ofNat`. -/
theorem map_invOf_ofNat {R S F : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : R)]
    [Invertible (ofNat(n) : S)] : f ⅟(ofNat(n) : R) = ⅟(ofNat(n) : S) := by
  -- A numeral is a multiple of `1`, so it moves across products without associativity.
  have hn (x y : S) : x * (ofNat(n) * y) = ofNat(n) * x * y := by
    rw [← Nat.cast_ofNat, ← nsmul_eq_mul, ← nsmul_eq_mul, mul_smul_comm, smul_mul_assoc]
  calc f ⅟ofNat(n) = f ⅟ofNat(n) * (ofNat(n) * ⅟ofNat(n)) := by rw [mul_invOf_self, mul_one]
    _ = f (ofNat(n) * ⅟ofNat(n)) * ⅟ofNat(n) := by rw [hn, map_mul, map_ofNat]
    _ = ⅟ofNat(n) := by rw [mul_invOf_self, map_one, one_mul]

/-- A ring homomorphism from a division semiring sends the inverse `n⁻¹` of a numeral `n` to `⅟n`,
if `n` is invertible in the target. -/
theorem map_inv_ofNat {K S F : Type*} [DivisionSemiring K] [NonAssocSemiring S] [FunLike F K S]
    [RingHomClass F K S] (f : F) (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : S)] :
    f (ofNat(n))⁻¹ = ⅟(ofNat(n) : S) := by
  nontriviality S
  have hn : (ofNat(n) : K) ≠ 0 := fun h ↦
    Invertible.ne_zero (ofNat(n) : S) (by rw [← map_ofNat f n, h, map_zero])
  let := invertibleOfNonzero hn
  rw [← invOf_eq_inv, map_invOf_ofNat]

/-- An action of a monoid on a semiring by ring homomorphisms fixes the inverse of every natural
number that is invertible in the semiring. -/
@[simp]
theorem smul_invOf_natCast {G R : Type*} [Monoid G] [Semiring R] [MulSemiringAction G R] (g : G)
    (n : ℕ) [Invertible (n : R)] : g • ⅟(n : R) = ⅟(n : R) := by
  have hn : g • (n : R) = n := by
    rw [← MulSemiringAction.toRingHom_apply, map_natCast]
  refine (invOf_eq_left_inv ?_).symm
  calc g • ⅟(n : R) * n = g • (⅟(n : R) * n) := by rw [smul_mul', hn]
    _ = 1 := by rw [invOf_mul_self, smul_one]

end TauCeti

/-- An element commuting with `b` commutes with its ring inverse. -/
theorem Commute.ringInverse_right {M₀ : Type*} [MonoidWithZero M₀] {a b : M₀}
    (h : Commute a b) : Commute a (Ring.inverse b) := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit _ hb]
    exact Commute.zero_right a

/-- If `1 - x` is a unit, its inverse satisfies the resolvent identity
`Ring.inverse (1 - x) = 1 + x * Ring.inverse (1 - x)`. -/
theorem Ring.inverse_one_sub_eq {α : Type*} [Ring α] {x : α} (hu : IsUnit (1 - x)) :
    Ring.inverse (1 - x) = 1 + x * Ring.inverse (1 - x) := by
  have h := Ring.mul_inverse_cancel _ hu
  rw [sub_mul, one_mul] at h
  exact sub_eq_iff_eq_add.1 h
