/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The projection of a free algebra to the polynomials in one generator

For a generator `i` of a free algebra over a commutative semiring `R`, this file defines the algebra
map to the polynomial ring `R[X]` that sends `i` to `X` and the other generators to `0`. It is a
left inverse of the evaluation of polynomials at the generator `i`.

The composite of `FreeAlgebra.killCompl`, for the inclusion of the one generator `i`, with the
identification of the free algebra on one generator with `R[X]` is the same map.

## Main definitions

* `TauCeti.freeToPolynomial`: the projection.

## Main results

* `TauCeti.freeToPolynomial_aeval`: the projection is a left inverse of the evaluation of
  polynomials at the generator.
* `TauCeti.coeff_zero_freeToPolynomial`: the projection does not change the constant term.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Polynomial

variable {R I : Type*} [CommSemiring R] [DecidableEq I]

variable (R) in
/-- The algebra map from the free algebra to the polynomial ring with `i ↦ X` and `j ↦ 0` for
`j ≠ i`. -/
def freeToPolynomial (i : I) : FreeAlgebra R I →ₐ[R] R[X] :=
  lift R fun j => if j = i then X else 0

@[simp]
theorem freeToPolynomial_ι_self (i : I) : freeToPolynomial R i (ι R i) = X := by
  simp [freeToPolynomial]

@[simp]
theorem freeToPolynomial_ι_of_ne {i j : I} (hj : j ≠ i) : freeToPolynomial R i (ι R j) = 0 := by
  simp [freeToPolynomial, hj]

/-- `freeToPolynomial` is a left inverse of the evaluation of polynomials at the generator `i`. -/
@[simp]
theorem freeToPolynomial_aeval (i : I) (p : R[X]) :
    freeToPolynomial R i (aeval (ι R i) p) = p := by
  rw [← aeval_algHom_apply, freeToPolynomial_ι_self, aeval_X_left_apply]

/-- The constant coefficient of the image under `freeToPolynomial` is the constant term. -/
@[simp]
theorem coeff_zero_freeToPolynomial (i : I) (x : FreeAlgebra R I) :
    (freeToPolynomial R i x).coeff 0 = algebraMapInv x := by
  have h : (aeval (0 : R)).comp (freeToPolynomial R i) = algebraMapInv := by
    ext j
    by_cases hj : j = i <;> simp [freeToPolynomial, algebraMapInv, hj]
  rw [coeff_zero_eq_aeval_zero]
  exact DFunLike.congr_fun h x

end TauCeti
