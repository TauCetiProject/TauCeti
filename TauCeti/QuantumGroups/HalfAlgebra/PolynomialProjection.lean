/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.QuantumGroups.HalfAlgebra.Basic

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.FreeAlgebra

/-!
# The projection of Lusztig's half algebra to the polynomials in one generator

Consider the algebra map from the free algebra to the polynomial ring with `θᵢ ↦ X` and `θⱼ ↦ 0` for
`j ≠ i`. The pairing of `θᵢ^n` with `x` is the norm of `θᵢ^n` times the coefficient of `X^n` in the
image of `x`. So if all powers of `θᵢ` have nonzero norm, then the map is zero on the radical of the
pairing, and it gives an algebra map from Lusztig's half algebra to the polynomial ring.

## Main definitions

* `TauCeti.freeToPolynomial`: the algebra map from the free algebra.
* `TauCeti.halfToPolynomial`: the algebra map from the half algebra.

## Main results

* `TauCeti.coeff_freeToPolynomial_freeRemove`: `freeToPolynomial` turns the skew derivative at `i`
  into the `χᵢᵢ`-derivative of polynomials.
* `TauCeti.freePairing_ι_pow_left`: the pairing with `θᵢ^n` in terms of `freeToPolynomial`, without
  a condition on the norms.
* `TauCeti.halfPairing_generator_pow`: the pairing with `θᵢ^n` in terms of `halfToPolynomial`.
* `TauCeti.halfToPolynomial_aeval`: `halfToPolynomial` is a left inverse of the evaluation of
  polynomials at `θᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2, for the pairing and its radical.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Polynomial

variable {R I : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R)

variable (R) in
/-- The algebra map from the free algebra to the polynomial ring with `i ↦ X` and `j ↦ 0` for
`j ≠ i`. -/
def freeToPolynomial (i : I) : FreeAlgebra R I →ₐ[R] R[X] :=
  lift R fun j => if j = i then X else 0

@[simp]
theorem freeToPolynomial_ι_self (i : I) : freeToPolynomial R i (ι R i) = X := by
  simp [freeToPolynomial]

theorem freeToPolynomial_ι_of_ne {i j : I} (hj : j ≠ i) : freeToPolynomial R i (ι R j) = 0 := by
  simp [freeToPolynomial, hj]

/-- `freeToPolynomial` is a left inverse of the evaluation of polynomials at the generator `i`. -/
@[simp]
theorem freeToPolynomial_aeval (i : I) (p : R[X]) :
    freeToPolynomial R i (aeval (ι R i) p) = p := by
  rw [← aeval_algHom_apply, freeToPolynomial_ι_self, aeval_X_left_apply]

/-- `freeToPolynomial` turns the skew derivative `freeRemove χ i` into the `χᵢᵢ`-derivative of
polynomials, `X^(n+1) ↦ (1 + χᵢᵢ + ⋯ + χᵢᵢ^n) X^n`. -/
theorem coeff_freeToPolynomial_freeRemove (i : I) (x : FreeAlgebra R I) (n : ℕ) :
    (freeToPolynomial R i (freeRemove χ i x)).coeff n =
      (∑ m ∈ Finset.range (n + 1), χ i i ^ m) * (freeToPolynomial R i x).coeff (n + 1) := by
  induction x using FreeAlgebra.induction_ι_mul generalizing n with
  | one => simp [coeff_one]
  | smul r x hx => simp [hx, mul_left_comm]
  | add x y hx hy => simp [hx, hy, mul_add]
  | ι_mul j x hx =>
    rw [freeRemove_ι_mul]
    by_cases hj : j = i
    · subst hj
      cases n with
      | zero => simp
      | succ n =>
        simp only [ite_true, map_add, map_smul, map_mul, freeToPolynomial_ι_self, coeff_add,
          AddMonoidAlgebra.coeff_smul_apply, coeff_X_mul, hx, smul_eq_mul]
        rw [geom_sum_succ (n := n + 1)]
        ring
    · simp [freeToPolynomial_ι_of_ne hj, Ne.symm hj]

/-- The pairing with `θᵢ^n` is the norm of `θᵢ^n` times the coefficient of `X^n` in the image under
`freeToPolynomial`. -/
theorem freePairing_ι_pow_left (i : I) (n : ℕ) (x : FreeAlgebra R I) :
    freePairing χ (ι R i ^ n) x =
      freePairing χ (ι R i ^ n) (ι R i ^ n) * (freeToPolynomial R i x).coeff n := by
  induction n generalizing x with
  | zero =>
    have h : (algebraMapInv : FreeAlgebra R I →ₐ[R] R) =
        (aeval (0 : R)).comp (freeToPolynomial R i) := by
      ext j
      by_cases hj : j = i <;> simp [freeToPolynomial, hj]
    simp [h, coeff_zero_eq_aeval_zero]
  | succ n ih =>
    rw [freePairing_ι_pow_ι_pow, Finset.prod_range_succ, ← freePairing_ι_pow_ι_pow, pow_succ',
      freePairing_ι_mul_left, ih, coeff_freeToPolynomial_freeRemove, mul_assoc]

variable (hχ : ∀ i j, χ i j = χ j i) [IsDomain R]

/-- The algebra map from Lusztig's half algebra to the polynomial ring with `θᵢ ↦ X` and `θⱼ ↦ 0`
for `j ≠ i`, when the powers of `θᵢ` have nonzero norms. -/
def halfToPolynomial (i : I) (h : ∀ n : ℕ, freePairing χ (ι R i ^ n) (ι R i ^ n) ≠ 0) :
    Half χ hχ →ₐ[R] R[X] :=
  halfLift χ hχ (freeToPolynomial R i) fun x hx => by
    ext n
    refine (mul_eq_zero_iff_left (h n)).1 ?_
    rw [← freePairing_ι_pow_left, (isSymm_freePairing χ hχ).eq]
    exact mem_halfRadical.1 hx _

variable {i : I} (h : ∀ n : ℕ, freePairing χ (ι R i ^ n) (ι R i ^ n) ≠ 0)

@[simp]
theorem halfToPolynomial_halfMk (x : FreeAlgebra R I) :
    halfToPolynomial χ hχ i h (halfMk χ hχ x) = freeToPolynomial R i x :=
  halfLift_halfMk χ hχ _ _ x

@[simp]
theorem halfToPolynomial_generator_self :
    halfToPolynomial χ hχ i h (halfGenerator χ hχ i) = X := by
  rw [← halfMk_ι, halfToPolynomial_halfMk, freeToPolynomial_ι_self]

theorem halfToPolynomial_generator_of_ne {j : I} (hj : j ≠ i) :
    halfToPolynomial χ hχ i h (halfGenerator χ hχ j) = 0 := by
  rw [← halfMk_ι, halfToPolynomial_halfMk, freeToPolynomial_ι_of_ne hj]

/-- The pairing with `θᵢ^n` is the norm of `θᵢ^n` times the coefficient of `X^n` in the image under
`halfToPolynomial`. -/
theorem halfPairing_generator_pow (n : ℕ) (x : Half χ hχ) :
    halfPairing χ hχ (halfGenerator χ hχ i ^ n) x =
      freePairing χ (ι R i ^ n) (ι R i ^ n) * (halfToPolynomial χ hχ i h x).coeff n := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfToPolynomial_halfMk, ← halfMk_ι, ← map_pow, halfPairing_halfMk, freePairing_ι_pow_left]

/-- `halfToPolynomial` is a left inverse of the evaluation of polynomials at `θᵢ`. -/
@[simp]
theorem halfToPolynomial_aeval (p : R[X]) :
    halfToPolynomial χ hχ i h (aeval (halfGenerator χ hχ i) p) = p := by
  rw [← aeval_algHom_apply, halfToPolynomial_generator_self, aeval_X_left_apply]

end TauCeti
