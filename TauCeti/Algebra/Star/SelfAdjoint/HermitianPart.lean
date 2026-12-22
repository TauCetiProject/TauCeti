/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module

/-!
# The hermitian part over scalars with involution

Let `R` be a semiring with involution in which `2` is invertible, and let `A` be an `R`-module with
a compatible involution, such as the square matrices over a commutative `R` with conjugate
transposition. The hermitian part of `x` is the self-adjoint element `(x + star x) / 2`. Mathlib's
`selfAdjointPart` is the same map over scalars with trivial involution, where it is linear; for a
nontrivial involution on `R` it is only additive.

## Main definitions

* `TauCeti.hermitianPart`: the additive map `x ↦ (x + star x) / 2` from `A` to `selfAdjoint A`.

## Main results

* `TauCeti.hermitianPart_add_star`: the hermitian part `h` of `x` has `h + star h = x + star x`.
* `TauCeti.hermitianPart_coe`: a self-adjoint element is its own hermitian part.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [Semiring R] [StarRing R] [Invertible (2 : R)]
  [AddCommGroup A] [StarAddMonoid A] [Module R A] [StarModule R A]

/-- The **hermitian part** `(x + star x) / 2` of an element of a module with involution, over
scalars with a possibly nontrivial involution. -/
def hermitianPart : A →+ selfAdjoint A where
  toFun x := ⟨(⅟2 : R) • (x + star x), by
    have h2 : star (⅟2 : R) = ⅟2 := ((IsSelfAdjoint.invOf_iff (2 : R)).2 (.ofNat 2)).star_eq
    rw [selfAdjoint.mem_iff, star_smul, h2, star_add, star_star, add_comm]⟩
  map_zero' := by ext; simp
  map_add' x y := by
    ext
    simp only [star_add, AddSubgroup.coe_add, ← smul_add]
    rw [add_add_add_comm]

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
  rw [hermitianPart_apply_coe, selfAdjoint.star_val_eq, smul_add,
    invOf_two_smul_add_invOf_two_smul]

end TauCeti
