/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Star.RootQuotient
import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.Polynomial.Star
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp

/-!
# Gluing root quotients from local self-adjointness

Let `A` be a star algebra over a commutative semiring `R` and `γ : A`. This file provides two
algebraic tools for transferring `Polynomial.IsRootQuotient` relations at `γ` from local
algebra homomorphisms `θ i : R[X] →ₐ[R] B i` and polynomial inverses of `γ`.

## Main results

* `TauCeti.star_aeval_eq_aeval_comp`: if `γ * star γ = 1` and `aeval γ v * γ = 1`, then
  `star (aeval γ f) = aeval γ ((f.map (starRingEnd R)).comp v)`.
* `Polynomial.IsRootQuotient.charpoly_dvd_pow`: if a square matrix `γ` satisfies `γ * γᴴ = 1`,
  `aeval γ v * γ = 1`, and `IsRootQuotient N γ γ`, then `γ.charpoly` divides
  `(X * (N.map (starRingEnd R)).comp v - N) ^ Fintype.card n`.
* `TauCeti.isUnit_and_isRootQuotient_of_isSelfAdjoint`: if a family of `R`-algebra
  homomorphisms `θ i : R[X] →ₐ[R] B i` into star `R`-algebras detects equality at `γ`,
  `βx` and `βc` represent the adjoints of `x` and `c` both at `γ` and under every `θ i`,
  `x` has a right inverse `x'` under every `θ i`, and `star (θ i c) * θ i x` is self-adjoint
  for every `i`, then `aeval γ x` is a unit and every root quotient of `x` at `γ` is a root
  quotient of `c` at `γ`.
* `TauCeti.isUnit_and_isRootQuotient_of_isSelfAdjoint_comp`: specialization of the preceding
  theorem to the polynomial adjoint `f ↦ (f.map (starRingEnd R)).comp v`.

## Provenance

Adapted from `New.U.conjTranspose_aeval`, `New.IsRootQuotient.charpoly_dvd_pow`, and
`New.isUnit_and_isRootQuotient_of_isSelfAdjoint` in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean`
of `grh-lean` (<https://github.com/lsernau/grh-lean>, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from unitary matrices over a commutative star ring to arbitrary star algebras.
-/

public section

open Matrix Polynomial

namespace TauCeti

/-- If `γ * star γ = 1` and `aeval γ v` is a left inverse of `γ`, then the adjoint of `aeval γ f`
is obtained by conjugating the coefficients of `f` and composing with `v`. -/
theorem star_aeval_eq_aeval_comp {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A]
    [Algebra R A] [StarRing A] [StarModule R A] {γ : A} {v : R[X]}
    (hγ : γ * star γ = 1) (hv : aeval γ v * γ = 1) (f : R[X]) :
    star (aeval γ f) = aeval γ ((f.map (starRingEnd R)).comp v) := by
  have h_inv : star γ = aeval γ v := by
    calc star γ = (aeval γ v * γ) * star γ := by rw [hv, one_mul]
      _ = aeval γ v * (γ * star γ) := mul_assoc _ _ _
      _ = aeval γ v := by rw [hγ, mul_one]
  rw [star_aeval, h_inv, aeval_comp]

/-- If a matrix `γ` satisfies `γ * γᴴ = 1`, `aeval γ v * γ = 1`, and `IsRootQuotient N γ γ`, then
`γ.charpoly` divides `(X * (N.map (starRingEnd R)).comp v - N) ^ Fintype.card n`. -/
theorem _root_.Polynomial.IsRootQuotient.charpoly_dvd_pow {R n : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {γ : Matrix n n R} {v N : R[X]}
    (hγ : γ * γᴴ = 1) (hv : aeval γ v * γ = 1) (hN : IsRootQuotient N γ γ) :
    γ.charpoly ∣ (X * (N.map (starRingEnd R)).comp v - N) ^ Fintype.card n := by
  let D : R[X] := X * (N.map (starRingEnd R)).comp v - N
  have h_vanish : aeval γ D = 0 := by
    rw [map_sub, map_mul, aeval_X, ← TauCeti.star_aeval_eq_aeval_comp hγ hv,
      isRootQuotient_iff.mp hN, sub_self]
  have h_dvd : γ.charpoly ∣ (aeval γ D).charpoly.comp D := γ.charpoly_dvd_charpoly_aeval_comp D
  rwa [h_vanish, Matrix.charpoly_zero, X_pow_comp] at h_dvd

/-- Let `θ i : R[X] →ₐ[R] B i` detect equality of polynomial values at `γ`, and let `βx`, `βc`
represent the adjoints of `x`, `c` both at `γ` and under every `θ i`. If `θ i x * θ i x' = 1`
and `star (θ i c) * θ i x` is self-adjoint for every `i`, then `aeval γ x` is a unit and every
root quotient of `x` at `γ` is a root quotient of `c` at `γ`. -/
theorem isUnit_and_isRootQuotient_of_isSelfAdjoint {R A ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [StarRing A] {B : ι → Type*} [∀ i, Semiring (B i)] [∀ i, StarRing (B i)]
    [∀ i, Algebra R (B i)] {γ : A} (θ : ∀ i, R[X] →ₐ[R] B i)
    (h_glue : ∀ {f f' : R[X]}, (∀ i, θ i f = θ i f') → aeval γ f = aeval γ f')
    {x x' c βx βc : R[X]}
    (hβx_γ : star (aeval γ x) = aeval γ βx) (hβc_γ : star (aeval γ c) = aeval γ βc)
    (hβx : ∀ i, θ i βx = star (θ i x)) (hβc : ∀ i, θ i βc = star (θ i c))
    (h_inv : ∀ i, θ i x * θ i x' = 1) (h_adj : ∀ i, IsSelfAdjoint (star (θ i c) * θ i x)) :
    IsUnit (aeval γ x) ∧ ∀ a : A, IsRootQuotient x γ a → IsRootQuotient c γ a := by
  have h_inv_γ : aeval γ x * aeval γ x' = 1 := by
    simpa only [map_mul, map_one] using
      h_glue (f := x * x') (f' := 1) fun i ↦ by rw [map_mul, h_inv, map_one]
  have h_inv_γ' : aeval γ x' * aeval γ x = 1 := by
    rw [← map_mul, mul_comm, map_mul, h_inv_γ]
  refine ⟨⟨⟨aeval γ x, aeval γ x', h_inv_γ, h_inv_γ'⟩, rfl⟩, fun a ha ↦ ?_⟩
  have hβ_eq : aeval γ βc = aeval γ (βx * (c * x')) := by
    refine h_glue fun i ↦ ?_
    have h_swap : star (θ i x) * θ i c = star (θ i c) * θ i x := by
      rw [← (h_adj i).star_eq, star_mul, star_star]
    rw [map_mul, map_mul, hβx, hβc, ← mul_assoc, h_swap, mul_assoc, h_inv, mul_one]
  rw [isRootQuotient_iff] at ha ⊢
  calc a * star (aeval γ c) = a * star (aeval γ x) * aeval γ (c * x') := by
        rw [hβc_γ, hβx_γ, hβ_eq, map_mul, mul_assoc]
    _ = aeval γ (c * (x * x')) := by rw [ha, ← map_mul, mul_left_comm]
    _ = aeval γ c := by rw [map_mul, map_mul, h_inv_γ, mul_one]

/-- Specialization of `TauCeti.isUnit_and_isRootQuotient_of_isSelfAdjoint` when the adjoint
on polynomials is given by coefficient conjugation composed with a polynomial inverse `v` of
`γ`. -/
theorem isUnit_and_isRootQuotient_of_isSelfAdjoint_comp {R A ι : Type*} [CommSemiring R]
    [StarRing R] [Semiring A] [Algebra R A] [StarRing A] [StarModule R A] {B : ι → Type*}
    [∀ i, Semiring (B i)] [∀ i, StarRing (B i)] [∀ i, Algebra R (B i)] {γ : A} {v : R[X]}
    (hγ : γ * star γ = 1) (hv : aeval γ v * γ = 1) (θ : ∀ i, R[X] →ₐ[R] B i)
    (h_glue : ∀ {f f' : R[X]}, (∀ i, θ i f = θ i f') → aeval γ f = aeval γ f')
    {x x' c : R[X]}
    (hβx : ∀ i, θ i ((x.map (starRingEnd R)).comp v) = star (θ i x))
    (hβc : ∀ i, θ i ((c.map (starRingEnd R)).comp v) = star (θ i c))
    (h_inv : ∀ i, θ i x * θ i x' = 1) (h_adj : ∀ i, IsSelfAdjoint (star (θ i c) * θ i x)) :
    IsUnit (aeval γ x) ∧ ∀ a : A, IsRootQuotient x γ a → IsRootQuotient c γ a :=
  isUnit_and_isRootQuotient_of_isSelfAdjoint θ h_glue (star_aeval_eq_aeval_comp hγ hv x)
    (star_aeval_eq_aeval_comp hγ hv c) hβx hβc h_inv h_adj

end TauCeti
