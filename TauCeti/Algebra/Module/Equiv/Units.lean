/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Units of a commutative semiring as linear automorphisms

Mathlib's `Units.mulLeftLinearEquiv` sends a unit `u` of a semiring to the multiplication by `u`, a
linear automorphism. For a commutative semiring `R`, as a module over itself, every linear
automorphism `e` is of this form, with `u = e 1`. This gives an isomorphism of groups
`LinearEquiv.unitsEquivAut R : Rˣ ≃* (R ≃ₗ[R] R)`, the linear counterpart of
`ContinuousLinearEquiv.unitsEquivAut`. It is the isomorphism `RingEquiv.moduleEndSelf` of `Rᵐᵒᵖ`
with the ring of endomorphisms of `R`, on units.

## Main definitions

* `LinearEquiv.unitsEquivAut`: the isomorphism `Rˣ ≃* (R ≃ₗ[R] R)`.

## Main results

* `LinearEquiv.unitsEquivAut_apply` and `LinearEquiv.unitsEquivAut_apply_symm`: a unit `u` acts as
  the multiplication by `u`, and the inverse automorphism as the multiplication by `u⁻¹`.
* `LinearEquiv.unitsEquivAut_symm_apply` and `LinearEquiv.inv_unitsEquivAut_symm_apply`: the unit of
  an automorphism `e` is `e 1`, and its inverse is `e.symm 1`.
-/

public section

namespace LinearEquiv

variable (R : Type*) [CommSemiring R]

/-- The linear automorphisms of a commutative semiring `R`, as a module over itself, are the
multiplications by units. This is the linear counterpart of `ContinuousLinearEquiv.unitsEquivAut`,
as an isomorphism of groups. -/
def unitsEquivAut : Rˣ ≃* (R ≃ₗ[R] R) :=
  (Units.mapEquiv ((RingEquiv.toOpposite R).trans (RingEquiv.moduleEndSelf R)).toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R R)

variable {R}

/-- The automorphism of `R` given by a unit `u` is the multiplication by `u`. -/
@[simp]
theorem unitsEquivAut_apply (u : Rˣ) (x : R) : unitsEquivAut R u x = u * x := by
  simp [unitsEquivAut, mul_comm]

/-- The inverse of the automorphism of `R` given by a unit `u` is the multiplication by `u⁻¹`. -/
@[simp]
theorem unitsEquivAut_apply_symm (u : Rˣ) (x : R) :
    (unitsEquivAut R u).symm x = ↑u⁻¹ * x := by
  rw [symm_apply_eq, unitsEquivAut_apply, Units.mul_inv_cancel_left]

/-- The unit of a linear automorphism of `R` is the image of `1`. -/
@[simp]
theorem unitsEquivAut_symm_apply (e : R ≃ₗ[R] R) : ((unitsEquivAut R).symm e : R) = e 1 := by
  rw [← mul_one ((unitsEquivAut R).symm e : R), ← unitsEquivAut_apply, MulEquiv.apply_symm_apply]

/-- The inverse of the unit of a linear automorphism of `R` is the preimage of `1`. -/
@[simp]
theorem inv_unitsEquivAut_symm_apply (e : R ≃ₗ[R] R) :
    (((unitsEquivAut R).symm e)⁻¹ : Rˣ) = e.symm 1 := by
  rw [← mul_one (((unitsEquivAut R).symm e)⁻¹ : Rˣ).val, ← unitsEquivAut_apply_symm,
    MulEquiv.apply_symm_apply]

end LinearEquiv
