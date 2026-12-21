/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The rational vector of an element of a group with zero

For a field `F`, the rationalized unit group `U(F) = ℚ ⊗ Fˣ` is the weight-one part of the
polylogarithmic complexes of Goncharov and of Goncharov–Rudenko, and their differentials and
cobrackets put rational functions of the arguments into it: a tensor slot `f(x, y)` stands for the
vector of the unit `f(x, y)`. Such a value may vanish at degenerate arguments, and the convention
is that the vector of `0` is `0`.

This file defines that vector, `TauCeti.unitVector x ∈ ℚ ⊗[ℤ] Additive G₀ˣ`, for an element `x`
of any group with zero `G₀`: the pure tensor `1 ⊗ x` when `x ≠ 0`, and `0` when `x = 0`. On
nonzero elements it turns products into sums, and a homomorphism of groups with zero, for instance
a field embedding, carries it to the vector of the image.

## Main definitions

* `TauCeti.unitVector x`: the vector `1 ⊗ x` of `x ≠ 0` in `ℚ ⊗[ℤ] Additive G₀ˣ`, and `0` at `0`.

## Main results

* `TauCeti.unitVector_mul`, `TauCeti.unitVector_inv` and `TauCeti.unitVector_div`: the vector is
  additive on nonzero elements.
* `TauCeti.unitVector_neg`: the vector does not see signs, `u(-x) = u(x)`.
* `TauCeti.unitVector_one_sub_inv`: in a field, `u(1 - 1/a) = u(1 - a) - u(a)`.
* `TauCeti.baseChange_unitVector`: compatibility with homomorphisms of groups with zero.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2, item 3.
-/

public section

noncomputable section

namespace TauCeti

open TensorProduct

variable {G₀ H₀ : Type*} [CommGroupWithZero G₀] [CommGroupWithZero H₀]

open Classical in
/-- The **rational vector** of an element `x` of a group with zero: the pure tensor
`1 ⊗ x ∈ ℚ ⊗[ℤ] Additive G₀ˣ` when `x ≠ 0`, and `0` when `x = 0`. For a field `F` this is the
vector `u(x)` of `x` in the rationalized unit group `U(F) = ℚ ⊗ Fˣ`, with the convention
`u(0) = 0`. -/
def unitVector (x : G₀) : ℚ ⊗[ℤ] Additive G₀ˣ :=
  if hx : x = 0 then 0 else (1 : ℚ) ⊗ₜ Additive.ofMul (Units.mk0 x hx)

@[simp]
theorem unitVector_zero : unitVector (0 : G₀) = 0 := by
  simp [unitVector]

theorem unitVector_of_ne_zero {x : G₀} (hx : x ≠ 0) :
    unitVector x = (1 : ℚ) ⊗ₜ Additive.ofMul (Units.mk0 x hx) := by
  simp [unitVector, hx]

@[simp]
theorem unitVector_coe (x : G₀ˣ) : unitVector (x : G₀) = (1 : ℚ) ⊗ₜ Additive.ofMul x := by
  simp [unitVector_of_ne_zero x.ne_zero]

@[simp]
theorem unitVector_one : unitVector (1 : G₀) = 0 := by
  rw [← Units.val_one, unitVector_coe, ofMul_one, tmul_zero]

theorem unitVector_mul {x y : G₀} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitVector (x * y) = unitVector x + unitVector y := by
  lift x to G₀ˣ using IsUnit.mk0 x hx
  lift y to G₀ˣ using IsUnit.mk0 y hy
  rw [← Units.val_mul, unitVector_coe, unitVector_coe, unitVector_coe, ofMul_mul, tmul_add]

/-- The vector of an inverse is the negative of the vector; at `0` both sides vanish. -/
@[simp]
theorem unitVector_inv (x : G₀) : unitVector x⁻¹ = -unitVector x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  lift x to G₀ˣ using IsUnit.mk0 x hx
  rw [← Units.val_inv_eq_inv_val, unitVector_coe, unitVector_coe, ofMul_inv, tmul_neg]

theorem unitVector_div {x y : G₀} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitVector (x / y) = unitVector x - unitVector y := by
  rw [div_eq_mul_inv, unitVector_mul hx (inv_ne_zero hy), unitVector_inv, sub_eq_add_neg]

/-- The vector does not see signs: `u(-x) = u(x)`, since `-1` is a torsion unit. At `0` both
sides vanish. -/
@[simp]
theorem unitVector_neg [HasDistribNeg G₀] (x : G₀) : unitVector (-x) = unitVector x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : -x ≠ 0 := fun h ↦ hx (by rw [← neg_neg x, h, neg_zero])
  have h := unitVector_mul hx' hx'
  rw [neg_mul_neg, unitVector_mul hx hx, ← two_smul ℚ, ← two_smul ℚ] at h
  rw [← one_smul ℚ (unitVector (-x)), ← inv_mul_cancel₀ (two_ne_zero' ℚ), mul_smul, ← h,
    ← mul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- In a field, `u(1 - 1/a) = u(1 - a) - u(a)`, since `1 - 1/a = -(1 - a)/a`; at `a = 0` and
`a = 1` both sides vanish. -/
theorem unitVector_one_sub_inv {F : Type*} [Field F] (a : F) :
    unitVector (1 - a⁻¹) = unitVector (1 - a) - unitVector a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne a 1 with rfl | ha1
  · simp
  rw [show 1 - a⁻¹ = -(1 - a) / a by rw [neg_sub, sub_div, div_self ha, one_div],
    unitVector_div (neg_ne_zero.2 (sub_ne_zero.2 ha1.symm)) ha, unitVector_neg]

/-- A homomorphism of groups with zero `f`, for instance a field embedding, carries the vector of
`x` to the vector of `f x` under the map `ℚ ⊗ G₀ˣ → ℚ ⊗ H₀ˣ` it induces on units. -/
@[simp]
theorem baseChange_unitVector {φ : Type*} [FunLike φ G₀ H₀] [MonoidWithZeroHomClass φ G₀ H₀]
    (f : φ) (x : G₀) :
    LinearMap.baseChange ℚ (MonoidHom.toAdditive (Units.map (f : G₀ →* H₀))).toIntLinearMap
      (unitVector x) = unitVector (f x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  lift x to G₀ˣ using IsUnit.mk0 x hx
  rw [show f x = (Units.map (f : G₀ →* H₀) x : H₀) by simp, unitVector_coe, unitVector_coe]
  simp

end TauCeti
