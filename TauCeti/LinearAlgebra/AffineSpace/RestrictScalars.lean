/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Restriction of scalars as an isomorphism of groups of affine automorphisms

Let `P` be an affine space over `V`, where `V` is a module over two rings `R` and `S`. If every
`S`-linear endomorphism of `V` commutes with the `R`-scalars and every `R`-linear endomorphism
commutes with the `S`-scalars (Mathlib's `LinearMap.CompatibleSMul V V R S` and
`LinearMap.CompatibleSMul V V S R`), then `P` has the same affine automorphisms over `R` as over
`S`: an affine automorphism over `S` is one over `R` with the same underlying function and with
linear part the restriction of scalars of its linear part. This is an isomorphism between the two
groups, compatible with linear parts through `LinearEquiv.restrictScalarsMulEquiv` and with
translations.

For `R = ℤ` and `S = ZMod n` the hypotheses are Mathlib's `LinearMap.CompatibleSMul.intModule` and
the instance `LinearMap.CompatibleSMul.zmodModule`, so an affine space `P` over a `ZMod n`-module
has the isomorphism
`AffineEquiv.restrictScalarsMulEquiv ℤ (ZMod n) P : (P ≃ᵃ[ZMod n] P) ≃* (P ≃ᵃ[ℤ] P)`.

## Main definitions

* `AffineEquiv.restrictScalarsMulEquiv`: the group isomorphism `(P ≃ᵃ[S] P) ≃* (P ≃ᵃ[R] P)`.
-/

public section

namespace AffineEquiv

variable (R S : Type*) {V : Type*} (P : Type*) [Ring R] [Ring S] [AddCommGroup V] [Module R V]
  [Module S V] [AddTorsor V P] [LinearMap.CompatibleSMul V V R S]
  [LinearMap.CompatibleSMul V V S R]

/-- For an affine space `P` over a module `V` over rings `R` and `S` such that every `S`-linear
endomorphism of `V` commutes with the `R`-scalars and every `R`-linear endomorphism with the
`S`-scalars, restriction of scalars is an isomorphism from the group of affine automorphisms of
`P` over `S` to the group of its affine automorphisms over `R`. It does not change the underlying
function, and it acts on linear parts as `LinearEquiv.restrictScalarsMulEquiv R S V`. -/
def restrictScalarsMulEquiv : (P ≃ᵃ[S] P) ≃* (P ≃ᵃ[R] P) where
  toFun e :=
    { toEquiv := e.toEquiv
      linear := e.linear.restrictScalars R
      map_vadd' := e.map_vadd }
  invFun e :=
    { toEquiv := e.toEquiv
      linear := e.linear.restrictScalars S
      map_vadd' := e.map_vadd }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {R S P}

/-- The isomorphism `AffineEquiv.restrictScalarsMulEquiv R S P` does not change the underlying
function. -/
@[simp]
theorem coe_restrictScalarsMulEquiv_apply (e : P ≃ᵃ[S] P) :
    ⇑(restrictScalarsMulEquiv R S P e) = e :=
  (rfl)

/-- The inverse of the isomorphism `AffineEquiv.restrictScalarsMulEquiv R S P` does not change the
underlying function. -/
@[simp]
theorem coe_restrictScalarsMulEquiv_symm_apply (e : P ≃ᵃ[R] P) :
    ⇑((restrictScalarsMulEquiv R S P).symm e) = e :=
  (rfl)

/-- The linear part of the image of `e` under `AffineEquiv.restrictScalarsMulEquiv R S P` is the
restriction of scalars to `R` of the linear part of `e`, its image under
`LinearEquiv.restrictScalarsMulEquiv R S V`. -/
@[simp]
theorem linear_restrictScalarsMulEquiv_apply (e : P ≃ᵃ[S] P) :
    (restrictScalarsMulEquiv R S P e).linear = e.linear.restrictScalars R :=
  (rfl)

/-- The linear part of the image of `e` under the inverse of
`AffineEquiv.restrictScalarsMulEquiv R S P` is the restriction of scalars to `S` of the linear
part of `e`. -/
@[simp]
theorem linear_restrictScalarsMulEquiv_symm_apply (e : P ≃ᵃ[R] P) :
    ((restrictScalarsMulEquiv R S P).symm e).linear = e.linear.restrictScalars S :=
  (rfl)

/-- The isomorphism `AffineEquiv.restrictScalarsMulEquiv R S P` sends the translation by `v` to
the translation by `v`. -/
@[simp]
theorem restrictScalarsMulEquiv_constVAdd (v : V) :
    restrictScalarsMulEquiv R S P (constVAdd S P v) = constVAdd R P v :=
  AffineEquiv.ext fun _ ↦ rfl

/-- The inverse of the isomorphism `AffineEquiv.restrictScalarsMulEquiv R S P` sends the
translation by `v` to the translation by `v`. -/
@[simp]
theorem restrictScalarsMulEquiv_symm_constVAdd (v : V) :
    (restrictScalarsMulEquiv R S P).symm (constVAdd R P v) = constVAdd S P v :=
  AffineEquiv.ext fun _ ↦ rfl

end AffineEquiv
