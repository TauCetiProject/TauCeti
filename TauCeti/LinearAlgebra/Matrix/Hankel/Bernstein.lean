/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import TauCeti.LinearAlgebra.Matrix.Hankel
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Bernstein.Basic

/-!
# The Riesz functional on Bernstein polynomials

For a sequence `m` in a commutative ring, the Riesz functional `L_m` of `X ^ k (1 - X) ^ n` is
the alternating sum `∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j)`. The values
`L_m (bernsteinPolynomial R n j)` sum to `m 0`, and their binomial moments are
`∑_{j ≤ n} C(j, k) L_m (bernsteinPolynomial R n j) = C(n, k) m k`. These are the identities
behind Hausdorff's moment theorem for completely monotone sequences.

## Main statements

* `TauCeti.rieszFunctional_X_pow_mul_one_sub_X_pow`: the Riesz functional of
  `X ^ k (1 - X) ^ n`.
* `TauCeti.sum_rieszFunctional_bernsteinPolynomial`: the values on the Bernstein polynomials of
  degree `n` sum to `m 0`.
* `TauCeti.sum_choose_mul_rieszFunctional_bernsteinPolynomial`: their binomial moments.
-/

public section

open Polynomial Finset

namespace TauCeti

/-- The Riesz functional of `X ^ k (1 - X) ^ n` is `∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j)`. -/
theorem rieszFunctional_X_pow_mul_one_sub_X_pow {R : Type*} [CommRing R] (m : ℕ → R)
    (k n : ℕ) : rieszFunctional m (X ^ k * (1 - X) ^ n) =
      ∑ j ∈ range (n + 1), (-1 : R) ^ j * (n.choose j : R) * m (k + j) := by
  rw [sub_eq_neg_add, add_pow, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have hj : (X : R[X]) ^ k * ((-X) ^ j * 1 ^ (n - j) * (n.choose j : R[X])) =
      C ((-1 : R) ^ j * n.choose j) * X ^ (k + j) := by
    simp only [neg_pow (X : R[X]), one_pow, mul_one, pow_add, map_mul, map_pow, map_neg,
      map_one, map_natCast]
    ring
  rw [hj, C_mul_X_pow_eq_monomial, rieszFunctional_monomial]

/-- The Riesz functional values of the Bernstein polynomials of degree `n` sum to `m 0`. -/
theorem sum_rieszFunctional_bernsteinPolynomial {R : Type*} [CommRing R] (m : ℕ → R) (n : ℕ) :
    ∑ j ∈ range (n + 1), rieszFunctional m (bernsteinPolynomial R n j) = m 0 := by
  rw [← map_sum, bernsteinPolynomial.sum, rieszFunctional_one]

/-- The binomial moments of the Riesz functional values of the Bernstein polynomials:
`∑_{j ≤ n} C(j, k) L_m (bernsteinPolynomial R n j) = C(n, k) m k`. -/
theorem sum_choose_mul_rieszFunctional_bernsteinPolynomial {R : Type*} [CommRing R]
    (m : ℕ → R) (n k : ℕ) :
    ∑ j ∈ range (n + 1), (j.choose k : R) * rieszFunctional m (bernsteinPolynomial R n j) =
      n.choose k * m k := by
  have h := congrArg (rieszFunctional m) (bernsteinPolynomial.sum_choose_smul R n k)
  simp only [map_sum, map_nsmul, rieszFunctional_X_pow] at h
  simpa only [nsmul_eq_mul] using h

end TauCeti
