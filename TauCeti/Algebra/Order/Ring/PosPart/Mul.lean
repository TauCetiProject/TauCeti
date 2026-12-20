/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Positive-part product identities

For a lattice-ordered additive group with ring multiplication,
`b⁺ * c + (-b) * (c ⊓ 0) = b⁺ * c⁺ - b⁻ * c⁻`.
Multiplication need not be commutative or compatible with the order. In the integer case this
rewrites tropical coefficient mutation contributions as exchange-matrix corrections.

In a linearly ordered non-unital non-associative ring with left monotone multiplication
(`PosMulMono R`), multiplying on the left by a nonnegative element `0 ≤ a` commutes with taking
positive and negative parts (`TauCeti.posPart_mul_of_nonneg_left` and
`TauCeti.negPart_mul_of_nonneg_left`). In a linearly ordered ring the squares of the positive and
the negative part are at most the square (`TauCeti.posPart_sq_le_sq`, `TauCeti.negPart_sq_le_sq`).
-/

public section

namespace TauCeti

/-- Rewrites `b⁺ * c + (-b) * (c ⊓ 0)` as `b⁺ * c⁺ - b⁻ * c⁻` in terms of positive and
negative parts. Here `c ⊓ 0` is the infimum with zero, namely `-c⁻`. -/
theorem posPart_mul_add_neg_mul_inf_zero {R : Type*} [Ring R] [Lattice R]
    [AddLeftMono R] (b c : R) :
    b⁺ * c + (-b) * (c ⊓ 0) = b⁺ * c⁺ - b⁻ * c⁻ := by
  have hc : c ⊓ 0 = -c⁻ := by rw [negPart_eq_neg_inf_zero, neg_neg]
  calc
    b⁺ * c + (-b) * (c ⊓ 0) =
        b⁺ * (c⁺ - c⁻) + (b⁺ - b⁻) * c⁻ := by
      rw [posPart_sub_negPart, posPart_sub_negPart, hc, neg_mul_neg]
    _ = b⁺ * c⁺ - b⁻ * c⁻ := by noncomm_ring

/-- Multiplying on the left by a nonnegative element commutes with taking the positive part. -/
theorem posPart_mul_of_nonneg_left {R : Type*} [NonUnitalNonAssocRing R] [LinearOrder R]
    [PosMulMono R] {a : R} (ha : 0 ≤ a) (b : R) : (a * b)⁺ = a * b⁺ := by
  have hmono : Monotone (a * ·) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha
  simpa only [posPart_def, mul_zero] using (hmono.map_max (a := b) (b := 0)).symm

/-- Multiplying on the left by a nonnegative element commutes with taking the negative part. -/
theorem negPart_mul_of_nonneg_left {R : Type*} [NonUnitalNonAssocRing R] [LinearOrder R]
    [PosMulMono R] {a : R} (ha : 0 ≤ a) (b : R) : (a * b)⁻ = a * b⁻ := by
  have hmono : Monotone (a * ·) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha
  simpa only [negPart_def, mul_neg, mul_zero] using (hmono.map_max (a := -b) (b := 0)).symm

/-- The square of the positive part is at most the square. -/
theorem posPart_sq_le_sq {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (a : R) :
    a⁺ ^ 2 ≤ a ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [posPart_eq_self.2 h]
  · rw [posPart_eq_zero.2 h, zero_pow two_ne_zero]
    exact sq_nonneg a

/-- The square of the negative part is at most the square. -/
theorem negPart_sq_le_sq {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (a : R) :
    a⁻ ^ 2 ≤ a ^ 2 := by
  simpa only [posPart_neg, neg_sq] using posPart_sq_le_sq (-a)

end TauCeti
