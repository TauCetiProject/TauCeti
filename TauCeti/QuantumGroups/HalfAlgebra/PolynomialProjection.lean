/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.PolynomialProjection
public import TauCeti.Algebra.Polynomial.QDerivative
public import TauCeti.QuantumGroups.HalfAlgebra.Basic

import TauCeti.Algebra.FreeAlgebra

/-!
# The projection of Lusztig's half algebra to the polynomials in one generator

Let `R` be a commutative ring and let `χ` be a symmetric matrix over `R`, which defines Lusztig's
pairing on the free algebra. The algebra map `freeToPolynomial` from the free algebra to `R[X]`
sends `θᵢ` to `X` and `θⱼ` to `0` for `j ≠ i`. The pairing of `θᵢ^n` with `x` is the norm of `θᵢ^n`
times the coefficient of `X^n` in the image of `x`. Suppose that for every `n` the norm of `θᵢ^n` is
a regular element of `R`, that is, not a zero divisor. Then the map is zero on the radical of the
pairing, and it gives an algebra map from Lusztig's half algebra to the polynomial ring. Over an
integral domain the condition is that the norms are not zero.

## Main definitions

* `TauCeti.halfToPolynomial`: the algebra map from the half algebra to `R[X]`.

## Main results

* `TauCeti.freeToPolynomial_freeRemove`: `freeToPolynomial` turns the skew derivative at `i` into
  the `χᵢᵢ`-derivative of polynomials, `Polynomial.qDerivative`.
* `TauCeti.freePairing_ι_pow_left`: the pairing with `θᵢ^n` in terms of `freeToPolynomial`, without
  a condition on the norms.
* `TauCeti.halfPairing_generator_pow_left`: the pairing with `θᵢ^n` in terms of `halfToPolynomial`.
* `TauCeti.halfToPolynomial_halfRemove`: `halfToPolynomial` turns the skew derivative of the half
  algebra into the `χᵢᵢ`-derivative of polynomials.
* `TauCeti.coeff_zero_halfToPolynomial`: the constant coefficient is the augmentation.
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

section Free

variable {R I : Type*} [CommSemiring R] [DecidableEq I] (χ : I → I → R)

/-- `freeToPolynomial` turns the skew derivative `freeRemove χ i` into the `χᵢᵢ`-derivative of
polynomials. -/
theorem freeToPolynomial_freeRemove (i : I) (x : FreeAlgebra R I) :
    freeToPolynomial R i (freeRemove χ i x) =
      qDerivative (χ i i) (freeToPolynomial R i x) := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r x hx => simp only [map_smul, hx]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul j x hx =>
    rw [freeRemove_ι_mul]
    by_cases hj : j = i
    · subst hj
      simp [hx, qDerivative_mul, smul_eq_C_mul, mul_assoc]
    · simp [hj, Ne.symm hj]

/-- The coefficients of the image of `freeRemove χ i x` under `freeToPolynomial`: the coefficient of
`X^n` is `1 + χᵢᵢ + ⋯ + χᵢᵢ^n` times the coefficient of `X^(n+1)` in the image of `x`. -/
theorem coeff_freeToPolynomial_freeRemove (i : I) (x : FreeAlgebra R I) (n : ℕ) :
    (freeToPolynomial R i (freeRemove χ i x)).coeff n =
      (∑ m ∈ Finset.range (n + 1), χ i i ^ m) * (freeToPolynomial R i x).coeff (n + 1) := by
  rw [freeToPolynomial_freeRemove, coeff_qDerivative, mul_comm]

/-- The pairing with `θᵢ^n` is the norm of `θᵢ^n` times the coefficient of `X^n` in the image under
`freeToPolynomial`. -/
theorem freePairing_ι_pow_left (i : I) (n : ℕ) (x : FreeAlgebra R I) :
    freePairing χ (ι R i ^ n) x =
      freePairing χ (ι R i ^ n) (ι R i ^ n) * (freeToPolynomial R i x).coeff n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [freePairing_ι_pow_ι_pow, Finset.prod_range_succ, ← freePairing_ι_pow_ι_pow, pow_succ',
      freePairing_ι_mul_left, ih, coeff_freeToPolynomial_freeRemove, mul_assoc]

end Free

section Half

variable {R I : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R)
variable (hχ : ∀ i j, χ i j = χ j i)

/-- The algebra map from Lusztig's half algebra to the polynomial ring with `θᵢ ↦ X` and `θⱼ ↦ 0`
for `j ≠ i`, over a commutative ring `R`, for a symmetric `χ` such that the norm of every power of
`θᵢ` is regular in `R`. -/
def halfToPolynomial (i : I)
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    Half χ hχ →ₐ[R] R[X] :=
  halfLift χ hχ (freeToPolynomial R i) fun x hx => by
    ext n
    refine (h n).mul_left_eq_zero_iff.1 ?_
    rw [← freePairing_ι_pow_left, (isSymm_freePairing χ hχ).eq]
    exact mem_halfRadical.1 hx _

variable {i : I} (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n)))

@[simp]
theorem halfToPolynomial_halfMk (x : FreeAlgebra R I) :
    halfToPolynomial χ hχ i h (halfMk χ hχ x) = freeToPolynomial R i x :=
  halfLift_halfMk χ hχ _ _ x

@[simp]
theorem halfToPolynomial_generator_self :
    halfToPolynomial χ hχ i h (halfGenerator χ hχ i) = X := by
  rw [← halfMk_ι, halfToPolynomial_halfMk, freeToPolynomial_ι_self]

@[simp]
theorem halfToPolynomial_generator_of_ne {j : I} (hj : j ≠ i) :
    halfToPolynomial χ hχ i h (halfGenerator χ hχ j) = 0 := by
  rw [← halfMk_ι, halfToPolynomial_halfMk, freeToPolynomial_ι_of_ne hj]

/-- The constant coefficient of the image under `halfToPolynomial` is the augmentation. -/
@[simp]
theorem coeff_zero_halfToPolynomial (x : Half χ hχ) :
    (halfToPolynomial χ hχ i h x).coeff 0 = halfAugmentation χ hχ x := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfToPolynomial_halfMk, coeff_zero_freeToPolynomial, halfAugmentation_halfMk]

/-- `halfToPolynomial` turns the skew derivative `halfRemove χ hχ i` into the `χᵢᵢ`-derivative of
polynomials. -/
theorem halfToPolynomial_halfRemove (x : Half χ hχ) :
    halfToPolynomial χ hχ i h (halfRemove χ hχ i x) =
      qDerivative (χ i i) (halfToPolynomial χ hχ i h x) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfRemove_halfMk, halfToPolynomial_halfMk, halfToPolynomial_halfMk,
    freeToPolynomial_freeRemove]

/-- The coefficients of the image of `halfRemove χ hχ i x` under `halfToPolynomial`: the coefficient
of `X^n` is `1 + χᵢᵢ + ⋯ + χᵢᵢ^n` times the coefficient of `X^(n+1)` in the image of `x`. -/
theorem coeff_halfToPolynomial_halfRemove (x : Half χ hχ) (n : ℕ) :
    (halfToPolynomial χ hχ i h (halfRemove χ hχ i x)).coeff n =
      (∑ m ∈ Finset.range (n + 1), χ i i ^ m) *
        (halfToPolynomial χ hχ i h x).coeff (n + 1) := by
  rw [halfToPolynomial_halfRemove, coeff_qDerivative, mul_comm]

/-- The pairing with `θᵢ^n` is the norm of `θᵢ^n` times the coefficient of `X^n` in the image under
`halfToPolynomial`. -/
theorem halfPairing_generator_pow_left (n : ℕ) (x : Half χ hχ) :
    halfPairing χ hχ (halfGenerator χ hχ i ^ n) x =
      freePairing χ (ι R i ^ n) (ι R i ^ n) * (halfToPolynomial χ hχ i h x).coeff n := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfToPolynomial_halfMk, ← halfMk_ι, ← map_pow, halfPairing_halfMk, freePairing_ι_pow_left]

/-- `halfToPolynomial` is a left inverse of the evaluation of polynomials at `θᵢ`. -/
@[simp]
theorem halfToPolynomial_aeval (p : R[X]) :
    halfToPolynomial χ hχ i h (aeval (halfGenerator χ hχ i) p) = p := by
  rw [← aeval_algHom_apply, halfToPolynomial_generator_self, aeval_X_left_apply]

end Half

end TauCeti
