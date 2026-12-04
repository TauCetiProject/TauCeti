/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Roots of unity in quadratic algebras

`QuadraticAlgebra.unitsOmega` lifts the basis element `ω` to a unit when the constant parameter
is `-1`, using its norm. When `2 ≠ 0` in the coefficient ring,
`QuadraticAlgebra.isPrimitiveRoot_unitsOmega_neg_one_zero` and
`QuadraticAlgebra.isPrimitiveRoot_unitsOmega_neg_one_one` give its orders in
`QuadraticAlgebra R (-1) 0` and `QuadraticAlgebra R (-1) 1`, respectively.
-/

public section

namespace QuadraticAlgebra

/-- In a quadratic algebra over an additive group with one where `2 ≠ 0`, `-1` differs from `1`. -/
theorem neg_one_ne_one {R : Type*} [AddGroupWithOne R] [NeZero (2 : R)] {a b : R} :
    (-1 : QuadraticAlgebra R a b) ≠ 1 := by
  intro h
  have hre : (-1 : R) = 1 := congrArg re h
  exact (two_ne_zero : (2 : R) ≠ 0)
    (by simpa only [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp hre)

/-- The basis element `ω` in `QuadraticAlgebra R (-1) b`, viewed as a unit via its norm `1`. -/
def unitsOmega {R : Type*} [CommRing R] (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  Unitary.toUnits ⟨ω, mem_unitary (by simp [norm_def])⟩

/-- The underlying element of `unitsOmega b` is the basis element `ω`. -/
@[simp] theorem coe_unitsOmega {R : Type*} [CommRing R] (b : R) :
    (↑(unitsOmega b) : QuadraticAlgebra R (-1) b) = ω := by
  rw [unitsOmega, Unitary.val_toUnits_apply]

/-- The inverse of `unitsOmega b` has underlying element the conjugate of `ω`. -/
@[simp] theorem coe_unitsOmega_inv {R : Type*} [CommRing R] (b : R) :
    (↑((unitsOmega b)⁻¹) : QuadraticAlgebra R (-1) b) = star ω := by
  rw [unitsOmega, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- In the Gaussian model over a commutative ring with `2 ≠ 0`, the unit `ω` is a primitive
fourth root of unity. -/
theorem isPrimitiveRoot_unitsOmega_neg_one_zero {R : Type*} [CommRing R] [NeZero (2 : R)] :
    IsPrimitiveRoot (unitsOmega (0 : R)) 4 := by
  rw [← IsPrimitiveRoot.coe_units_iff, coe_unitsOmega, IsPrimitiveRoot.iff_orderOf]
  have hsq : (ω : QuadraticAlgebra R (-1) 0) ^ 2 = -1 := by
    rw [sq, omega_mul_omega_eq_mk]
    ext <;> norm_num
  have hfour : (ω : QuadraticAlgebra R (-1) 0) ^ 4 = 1 := by
    have h : (4 : ℕ) = 2 * 2 := by norm_num
    rw [h, pow_mul, hsq, neg_one_sq]
  have hne : (ω : QuadraticAlgebra R (-1) 0) ^ 2 ≠ 1 := hsq ▸ neg_one_ne_one
  simpa only [Nat.reduceAdd, Nat.reducePow] using
    orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa only [pow_one] using hne)
      (by simpa only [Nat.reduceAdd, Nat.reducePow] using hfour)

/-- In the Eisenstein model over a commutative ring with `2 ≠ 0`, the unit `ω` is a primitive
sixth root of unity. -/
theorem isPrimitiveRoot_unitsOmega_neg_one_one {R : Type*} [CommRing R] [NeZero (2 : R)] :
    IsPrimitiveRoot (unitsOmega (1 : R)) 6 := by
  rw [← IsPrimitiveRoot.coe_units_iff, coe_unitsOmega, IsPrimitiveRoot.iff_orderOf]
  have hsq : (ω : QuadraticAlgebra R (-1) 1) ^ 2 = ⟨-1, 1⟩ := by
    rw [sq, omega_mul_omega_eq_mk]
  have hcube : (ω : QuadraticAlgebra R (-1) 1) ^ 3 = -1 := by
    rw [pow_succ', hsq, omega_mul_mk]
    ext <;> norm_num
  have hsix : (ω : QuadraticAlgebra R (-1) 1) ^ 6 = 1 := by
    have h : (6 : ℕ) = 3 * 2 := by norm_num
    rw [h, pow_mul, hcube, neg_one_sq]
  have hsq_ne : (ω : QuadraticAlgebra R (-1) 1) ^ 2 ≠ 1 := by
    rw [hsq]
    intro h
    have him : (1 : R) = 0 := congrArg im h
    exact (two_ne_zero : (2 : R) ≠ 0) (by rw [← one_add_one_eq_two, him, zero_add])
  apply orderOf_eq_of_pow_and_pow_div_prime hsix
  intro p hp hd
  have hp_le : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  interval_cases p <;> norm_num at hp <;> norm_num at hd <;> norm_num only [Nat.reduceDiv]
  · rw [hcube]
    exact neg_one_ne_one
  · exact hsq_ne

end QuadraticAlgebra
