/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module

/-!
# The hermitian part over scalars with involution

Let `R` be a semiring in which `2` is invertible, and let `A` be an `R`-module with an additive
involution, such as the square matrices over a commutative ring `R` with involution, under conjugate
transposition. The hermitian part of `x` is the self-adjoint element `(x + star x) / 2`. Mathlib's
`selfAdjointPart` is the same map over scalars with trivial involution, where it is linear; here it
is only additive. No compatibility between the scalars and the involution of `A` is needed.

## Main definitions

* `TauCeti.hermitianPart`: the additive map `x ↦ (x + star x) / 2` from `A` to `selfAdjoint A`.

## Main results

* `TauCeti.hermitianPart_add_star`: the hermitian part `h` of `x` has `h + star h = x + star x`.
* `TauCeti.hermitianPart_coe`: a self-adjoint element is its own hermitian part.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [Semiring R] [Invertible (2 : R)] [AddCommGroup A]
  [StarAddMonoid A] [Module R A]

/-- Half of `x + star x` is self-adjoint, whether or not the involution is compatible with the
scalars: it is the only element whose double is `x + star x`. -/
private theorem invOf_two_smul_add_star_mem_selfAdjoint (x : A) :
    (⅟2 : R) • (x + star x) ∈ selfAdjoint A := by
  have h_half (y : A) : (⅟2 : R) • (y + y) = y := by
    rw [smul_add, invOf_two_smul_add_invOf_two_smul]
  have h_double : (⅟2 : R) • (x + star x) + (⅟2 : R) • (x + star x) = x + star x :=
    invOf_two_smul_add_invOf_two_smul R _
  rw [selfAdjoint.mem_iff, ← h_half (star _), ← star_add, h_double, star_add, star_star,
    add_comm (star x)]

/-- The **hermitian part** `(x + star x) / 2` of an element of a module with involution, over any
scalars that contain `1 / 2`. -/
def hermitianPart : A →+ selfAdjoint A :=
  ((⅟2 : R) • (AddMonoidHom.id A + starAddEquiv.toAddMonoidHom)).codRestrict (selfAdjoint A)
    (invOf_two_smul_add_star_mem_selfAdjoint R)

/-- The hermitian part of `x` is `(x + star x) / 2`. -/
@[simp]
theorem hermitianPart_apply_coe (x : A) : (hermitianPart R x : A) = (⅟2 : R) • (x + star x) :=
  (rfl)

/-- The hermitian part of `x` has the same sum with its adjoint as `x`. -/
theorem hermitianPart_add_star (x : A) :
    (hermitianPart R x : A) + star (hermitianPart R x : A) = x + star x := by
  rw [selfAdjoint.star_val_eq, hermitianPart_apply_coe, invOf_two_smul_add_invOf_two_smul]

/-- A self-adjoint element is its own hermitian part. -/
@[simp]
theorem hermitianPart_coe (x : selfAdjoint A) : hermitianPart R (x : A) = x := by
  ext
  rw [hermitianPart_apply_coe, selfAdjoint.star_val_eq, smul_add, invOf_two_smul_add_invOf_two_smul]

end TauCeti
