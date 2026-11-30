/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Evaluating polynomial homogenizations at infinity

`Polynomial.aeval_homogenize_eq_sum` expands evaluation into a sum over the degree-`n`
monomials. `Polynomial.aeval_homogenize_of_eq_zero` isolates the term that survives when the
second coordinate is zero. Its specialization `Polynomial.aeval_homogenize_one_zero` computes
the value at infinity from the degree-`n` coefficient. In particular, a polynomial of degree
less than `n` contributes zero there.
-/

public section

namespace Polynomial

variable {S : Type*} [CommSemiring S]

/-- The value of the homogenization of degree `n` of `p` at `(a, b)` is the sum of the terms
`p_k a ^ k b ^ l` over `k + l = n`. -/
theorem aeval_homogenize_eq_sum {A : Type*} [CommSemiring A] [Algebra S A] (p : S[X]) (n : ℕ)
    (a b : A) :
    MvPolynomial.aeval ![a, b] (p.homogenize n) =
      ∑ kl ∈ Finset.antidiagonal n, algebraMap S A (p.coeff kl.1) * (a ^ kl.1 * b ^ kl.2) := by
  simp [homogenize, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

/-- At a point whose second coordinate vanishes, the homogenization of degree `n` of `p` takes
the value `p_n (x 0) ^ n`: only the monomial `X₀ ^ n` survives. -/
theorem aeval_homogenize_of_eq_zero {A : Type*} [CommSemiring A] [Algebra S A] (p : S[X])
    (n : ℕ) (x : Fin 2 → A) (hx : x 1 = 0) :
    MvPolynomial.aeval x (p.homogenize n) = algebraMap S A (p.coeff n) * x 0 ^ n := by
  have hx' : x = ![x 0, 0] := by
    ext i
    fin_cases i <;> simp [hx]
  rw [hx', aeval_homogenize_eq_sum, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨k, l⟩ hkl hne
    have hl : l ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hkl)
    simp [hl]
  · simp

/-- Evaluating the degree-`n` homogenization of `p` at `![1, 0]` gives the image of
`p.coeff n` in the evaluation algebra. -/
@[simp]
theorem aeval_homogenize_one_zero {A : Type*} [CommSemiring A] [Algebra S A] (p : S[X]) (n : ℕ) :
    MvPolynomial.aeval (![1, 0] : Fin 2 → A) (p.homogenize n) = algebraMap S A (p.coeff n) := by
  simpa using aeval_homogenize_of_eq_zero p n (![1, 0] : Fin 2 → A) rfl

end Polynomial
