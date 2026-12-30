/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
import TauCeti.Algebra.Module.Basic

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

* `TauCeti.selfAdjointPartAddHom_add_star`: the self-adjoint part `h` of `x` has
  `h + star h = x + star x`.
* `TauCeti.selfAdjointPartAddHom_star`: `x` and `star x` have the same self-adjoint part.
* `TauCeti.selfAdjointPartAddHom_eq_selfAdjointPart`: over scalars with trivial involution, it is
  Mathlib's `selfAdjointPart`.
* `TauCeti.selfAdjointPartAddHom_coe`: a self-adjoint element is its own self-adjoint part.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [Semiring R] [Invertible (2 : R)] [AddCommGroup A]
  [StarAddMonoid A] [Module R A]

/-- The **self-adjoint part** `(x + star x) / 2` of an element of a module with involution, as an
additive map, over any scalars that contain `1 / 2`. -/
def selfAdjointPartAddHom : A →+ selfAdjoint A :=
  ((⅟2 : R) • (AddMonoidHom.id A + starAddEquiv.toAddMonoidHom)).codRestrict (selfAdjoint A)
    fun x ↦ selfAdjoint.mem_iff.2 <| by
      have h_star (y : A) : star ((⅟2 : R) • y) = (⅟2 : R) • star y :=
        map_invOf_two_smul (starAddEquiv : A ≃+ A) R R y
      simp [h_star, add_comm]

/-- The self-adjoint part of `x` is `(x + star x) / 2`. -/
@[simp]
theorem selfAdjointPartAddHom_apply_coe (x : A) :
    (selfAdjointPartAddHom R x : A) = (⅟2 : R) • (x + star x) :=
  (rfl)

/-- The self-adjoint part of `x` has the same sum with its adjoint as `x`. -/
theorem selfAdjointPartAddHom_add_star (x : A) :
    (selfAdjointPartAddHom R x : A) + star (selfAdjointPartAddHom R x : A) = x + star x := by
  rw [selfAdjoint.star_val_eq, selfAdjointPartAddHom_apply_coe, invOf_two_smul_add_invOf_two_smul]

/-- An element and its adjoint have the same self-adjoint part. -/
@[simp high] -- Before `selfAdjointPartAddHom_eq_selfAdjointPart` rewrites the map.
theorem selfAdjointPartAddHom_star (x : A) :
    selfAdjointPartAddHom R (star x) = selfAdjointPartAddHom R x := by
  ext
  simp [add_comm]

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
