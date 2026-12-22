/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module

/-!
# The self-adjoint part over scalars with involution

Let `R` be a semiring in which `2` is invertible, and let `A` be an `R`-module with an additive
involution, such as the square matrices over a commutative ring `R` with involution, under conjugate
transposition. The self-adjoint part of `x` is `(x + star x) / 2`. Mathlib's `selfAdjointPart` is
the same map over scalars with trivial involution, where it is linear; here it is only additive. No
compatibility between the scalars and the involution of `A` is needed.

## Main definitions

* `TauCeti.selfAdjointPartAddHom`: the additive map `x ↦ (x + star x) / 2` from `A` to
  `selfAdjoint A`.

## Main results

* `TauCeti.selfAdjointPartAddHom_eq_selfAdjointPart`: over scalars with trivial involution, it is
  Mathlib's `selfAdjointPart`.
* `TauCeti.selfAdjointPartAddHom_coe`: a self-adjoint element is its own self-adjoint part.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [Semiring R] [Invertible (2 : R)] [AddCommGroup A]
  [StarAddMonoid A] [Module R A]

omit [StarAddMonoid A] in
/-- Halving commutes with every additive map, whether or not the map is compatible with the
scalars: half of `f x` is the only element whose double is `f x`. -/
private theorem map_invOf_two_smul {B : Type*} [AddCommGroup B] [Module R B] (f : A →+ B) (x : A) :
    f ((⅟2 : R) • x) = (⅟2 : R) • f x :=
  (invOf_smul_eq_iff.2 <| by
    rw [two_smul, ← map_add, invOf_two_smul_add_invOf_two_smul]).symm

/-- Half of `x + star x` is self-adjoint, whether or not the involution is compatible with the
scalars. -/
private theorem invOf_two_smul_add_star_mem_selfAdjoint (x : A) :
    (⅟2 : R) • (x + star x) ∈ selfAdjoint A := by
  have h_star (y : A) : star ((⅟2 : R) • y) = (⅟2 : R) • star y := by
    simpa using map_invOf_two_smul R (starAddEquiv : A ≃+ A).toAddMonoidHom y
  rw [selfAdjoint.mem_iff, h_star, star_add, star_star, add_comm]

/-- The **self-adjoint part** `(x + star x) / 2` of an element of a module with involution, as an
additive map, over any scalars that contain `1 / 2`. -/
def selfAdjointPartAddHom : A →+ selfAdjoint A :=
  ((⅟2 : R) • (AddMonoidHom.id A + starAddEquiv.toAddMonoidHom)).codRestrict (selfAdjoint A)
    (invOf_two_smul_add_star_mem_selfAdjoint R)

/-- The self-adjoint part of `x` is `(x + star x) / 2`. -/
@[simp]
theorem selfAdjointPartAddHom_apply_coe (x : A) :
    (selfAdjointPartAddHom R x : A) = (⅟2 : R) • (x + star x) :=
  (rfl)

/-- Over scalars with trivial involution, `selfAdjointPartAddHom` is Mathlib's linear map
`selfAdjointPart`. -/
@[simp]
theorem selfAdjointPartAddHom_eq_selfAdjointPart [StarMul R] [TrivialStar R] [StarModule R A]
    (x : A) : selfAdjointPartAddHom R x = selfAdjointPart R x :=
  Subtype.ext <| by rw [selfAdjointPartAddHom_apply_coe, selfAdjointPart_apply_coe]

/-- A self-adjoint element is its own self-adjoint part. -/
@[simp high] -- Before `selfAdjointPartAddHom_eq_selfAdjointPart` rewrites the map.
theorem selfAdjointPartAddHom_coe (x : selfAdjoint A) : selfAdjointPartAddHom R (x : A) = x := by
  ext
  rw [selfAdjointPartAddHom_apply_coe, selfAdjoint.star_val_eq, smul_add,
    invOf_two_smul_add_invOf_two_smul]

end TauCeti
