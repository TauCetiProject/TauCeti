/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.Ring.Commute
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Invertible elements and `Ring.inverse`

This file collects elementary lemmas on units in semirings, `Ring.inverse` in monoids with zero
and distributive negation, and the images of inverses of natural numbers and numerals under
unital additive homomorphisms:

* `IsUnit.eq_zero_of_add_self_eq_zero`: if `2` is a unit in a semiring, zero is the only element
  of any module over it that doubles to zero.
* `TauCeti.ringInverse_neg`: `Ring.inverse` commutes with negation.
* `TauCeti.ringInverse_neg_one_pow_mul`: multiplying on the left by `(-1) ^ k` commutes with
  `Ring.inverse`.
* `TauCeti.invertibleNatCastOfMap`, `TauCeti.invertibleOfNatOfMap`: an additive homomorphism
  preserving `1` transports invertibility of a natural number or numeral.
* `TauCeti.natCast_mul_map_invOf_natCast`, `TauCeti.ofNat_mul_map_invOf_ofNat`: an additive
  homomorphism preserving `1` sends `⅟n` to a right inverse of `n`.
* `TauCeti.map_invOf_natCast`, `TauCeti.map_invOf_ofNat`: an additive homomorphism preserving `1`
  sends `⅟n` to `⅟n`.
* `TauCeti.map_inv_natCast`, `TauCeti.map_inv_ofNat`: an additive homomorphism from a division
  semiring preserving `1` sends `n⁻¹` to `⅟n`.
* `TauCeti.smul_invOf_natCast`: a ring action fixes the inverse of an invertible natural number.
* `IsSquare.exists_eq_sq_sub_mul_sq`: over a commutative ring in which `2` is a unit,
  `x² - a y²` is universal when `a` is a square unit.
* `Commute.ringInverse_right`, `Commute.ringInverse_left`: an element commuting with `b` commutes
  with `Ring.inverse b`.
* `Ring.inverse_one_sub_eq`: the resolvent identity
  `Ring.inverse (1 - x) = 1 + x * Ring.inverse (1 - x)` when `1 - x` is a unit.
-/

public section

/-- If `2` is a unit in a semiring, only zero doubles to zero in any module over it. -/
theorem IsUnit.eq_zero_of_add_self_eq_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (h2 : IsUnit (2 : R)) : ∀ x : M, x + x = 0 → x = 0 := fun x hx ↦
  h2.smul_eq_zero.mp (by rwa [two_smul])

namespace TauCeti

section RingInverse

variable {R : Type*} [MonoidWithZero R] [HasDistribNeg R]

/-- `Ring.inverse` commutes with negation. -/
@[simp]
theorem ringInverse_neg (a : R) : Ring.inverse (-a) = -Ring.inverse a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [← Units.val_neg, Ring.inverse_unit, Ring.inverse_unit, inv_neg, Units.val_neg]
  · simp [Ring.inverse_non_unit, ha]

/-- Multiplying on the left by `(-1) ^ k` commutes with `Ring.inverse`. -/
@[simp]
theorem ringInverse_neg_one_pow_mul (k : ℕ) (a : R) :
    Ring.inverse ((-1 : R) ^ k * a) = (-1 : R) ^ k * Ring.inverse a := by
  rcases neg_one_pow_eq_or R k with h | h <;> simp [h]

end RingInverse

section MapInvOf

variable {R S F : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S]
  [AddMonoidHomClass F R S] [OneHomClass F R S]

/-- An additive homomorphism `f : R → S` preserving `1` makes `(n : S)` invertible if `(n : R)` is
invertible, with inverse `f ⅟(n : R)`. See note [reducible non-instances]. -/
abbrev invertibleNatCastOfMap (f : F) (n : ℕ) [Invertible (n : R)] : Invertible (n : S) where
  invOf := f ⅟(n : R)
  invOf_mul_self := by
    rw [← nsmul_eq_mul', ← map_nsmul, nsmul_eq_mul', invOf_mul_self, map_one]
  mul_invOf_self := by
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_invOf_self, map_one]

/-- An additive homomorphism `f : R → S` preserving `1` makes a numeral `n` invertible in `S` if
it is invertible in `R`. See note [reducible non-instances]. -/
abbrev invertibleOfNatOfMap (f : F) (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : R)] :
    Invertible (ofNat(n) : S) :=
  letI : Invertible (n : R) := (inferInstance : Invertible (ofNat(n) : R)).copy _ Nat.cast_ofNat
  (invertibleNatCastOfMap f n).copy _ Nat.cast_ofNat.symm

/-- An additive homomorphism preserving `1` sends `⅟(n : R)` to a right inverse of `n` in the
target: `(n : S) * f ⅟(n : R) = 1`. -/
theorem natCast_mul_map_invOf_natCast (f : F) (n : ℕ) [Invertible (n : R)] :
    (n : S) * f ⅟(n : R) = 1 :=
  (invertibleNatCastOfMap f n).mul_invOf_self

/-- An additive homomorphism preserving `1` sends `⅟n` to a right inverse of `n` in the target:
`n * f ⅟n = 1`. -/
theorem ofNat_mul_map_invOf_ofNat (f : F) (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : R)] :
    ofNat(n) * f ⅟(ofNat(n) : R) = 1 :=
  (invertibleOfNatOfMap f n).mul_invOf_self

/-- An additive homomorphism preserving `1` sends the inverse `⅟(n : R)` of a natural number to
`⅟(n : S)`. -/
theorem map_invOf_natCast (f : F) (n : ℕ) [Invertible (n : R)] [Invertible (n : S)] :
    f ⅟(n : R) = ⅟(n : S) := by
  -- A natural number cast is a multiple of `1`, so it moves across products without associativity.
  have hn (x y : S) : x * ((n : S) * y) = (n : S) * x * y := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, mul_smul_comm, smul_mul_assoc]
  calc f ⅟(n : R) = f ⅟(n : R) * ((n : S) * ⅟(n : S)) := by rw [mul_invOf_self, mul_one]
    _ = ((n : S) * f ⅟(n : R)) * ⅟(n : S) := hn _ _
    _ = ⅟(n : S) := by rw [natCast_mul_map_invOf_natCast, one_mul]

/-- An additive homomorphism preserving `1` sends the inverse `⅟n` of a numeral `n` to `⅟n`. This
is not a `simp` lemma: for the homomorphism `HahnSeries.C` it would loop with the `simp` lemma
`HahnSeries.invOf_ofNat`. -/
theorem map_invOf_ofNat (f : F) (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : R)]
    [Invertible (ofNat(n) : S)] : f ⅟(ofNat(n) : R) = ⅟(ofNat(n) : S) := by
  -- `Invertible.copy` preserves `⅟` definitionally.
  let : Invertible (n : R) := (inferInstance : Invertible (ofNat(n) : R)).copy _ Nat.cast_ofNat
  let : Invertible (n : S) := (inferInstance : Invertible (ofNat(n) : S)).copy _ Nat.cast_ofNat
  exact map_invOf_natCast f n

end MapInvOf

section MapInv

variable {K S F : Type*} [DivisionSemiring K] [NonAssocSemiring S] [FunLike F K S]
  [AddMonoidHomClass F K S] [OneHomClass F K S]

/-- An additive homomorphism from a division semiring preserving `1` sends `(n : K)⁻¹` to
`⅟(n : S)`, if `(n : S)` is invertible. -/
theorem map_inv_natCast (f : F) (n : ℕ) [Invertible (n : S)] : f (n : K)⁻¹ = ⅟(n : S) := by
  nontriviality S
  have hn : (n : K) ≠ 0 := fun h ↦
    Invertible.ne_zero (n : S) (by rw [← map_natCast' f (map_one f) n, h, map_zero])
  let := invertibleOfNonzero hn
  rw [← invOf_eq_inv, map_invOf_natCast]

/-- An additive homomorphism from a division semiring preserving `1` sends the inverse `n⁻¹` of a
numeral `n` to `⅟n`, if `n` is invertible in the target. -/
theorem map_inv_ofNat (f : F) (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : S)] :
    f (ofNat(n))⁻¹ = ⅟(ofNat(n) : S) := by
  -- `Invertible.copy` preserves `⅟` definitionally.
  let : Invertible (n : S) := (inferInstance : Invertible (ofNat(n) : S)).copy _ Nat.cast_ofNat
  rw [← Nat.cast_ofNat (n := n)]
  exact map_inv_natCast f n

end MapInv

/-- An action of a monoid on a semiring by ring homomorphisms fixes the inverse of every natural
number that is invertible in the semiring. -/
@[simp]
theorem smul_invOf_natCast {G R : Type*} [Monoid G] [Semiring R] [MulSemiringAction G R] (g : G)
    (n : ℕ) [Invertible (n : R)] : g • ⅟(n : R) = ⅟(n : R) := by
  simpa only [MulSemiringAction.toRingHom_apply] using
    map_invOf_natCast (MulSemiringAction.toRingHom G R g) n

end TauCeti

/-- **The norm form of a split quadratic algebra is universal.** In a commutative ring in which `2`
is a unit, if `a` is the square of a unit, then every `b` is of the form `x² - a y²`, for
instance with `x = (b + 1) / 2` and `y = (b - 1) / (2 s)` for `a = s²`. -/
theorem IsSquare.exists_eq_sq_sub_mul_sq {R : Type*} [CommRing R] {a : R}
    (ha : IsSquare a) (ha' : IsUnit a) (h2 : IsUnit (2 : R)) (b : R) :
    ∃ x y : R, b = x ^ 2 - a * y ^ 2 := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := isUnit_mul_self_iff.mp ha'
  obtain ⟨u, hu⟩ := h2
  have h2u : (↑u⁻¹ : R) * 2 = 1 := by rw [← hu, Units.inv_mul]
  refine ⟨↑u⁻¹ * (b + 1), ↑u⁻¹ * (b - 1) * ↑s⁻¹, ?_⟩
  linear_combination (-b * (2 * (↑u⁻¹ : R) + 1)) * h2u +
    ((↑u⁻¹ : R) ^ 2 * (b - 1) ^ 2 * ((s : R) * ↑s⁻¹ + 1)) * s.mul_inv

/-- An element commuting with `b` commutes with its ring inverse. -/
@[grind ←]
theorem Commute.ringInverse_right {M₀ : Type*} [MonoidWithZero M₀] {a b : M₀}
    (h : Commute a b) : Commute a (Ring.inverse b) := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    simpa [Ring.inverse_unit] using h.units_inv_right
  · simp [Ring.inverse_non_unit _ hb]

/-- An element commuting with `a` commutes with `Ring.inverse a` on the left. -/
@[grind ←]
theorem Commute.ringInverse_left {M₀ : Type*} [MonoidWithZero M₀] {a b : M₀}
    (h : Commute a b) : Commute (Ring.inverse a) b :=
  h.symm.ringInverse_right.symm

/-- If `1 - x` is a unit, its inverse satisfies the resolvent identity
`Ring.inverse (1 - x) = 1 + x * Ring.inverse (1 - x)`. -/
theorem Ring.inverse_one_sub_eq {α : Type*} [Ring α] {x : α} (hu : IsUnit (1 - x)) :
    Ring.inverse (1 - x) = 1 + x * Ring.inverse (1 - x) := by
  have h := Ring.mul_inverse_cancel _ hu
  rw [sub_mul, one_mul] at h
  exact sub_eq_iff_eq_add.1 h
