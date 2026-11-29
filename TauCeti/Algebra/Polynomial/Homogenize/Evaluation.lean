/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Evaluating polynomial homogenizations at infinity

`Polynomial.aeval_homogenize_one_zero` computes the value at `![1, 0]` from the monomial
expansion in `Polynomial.homogenize`.
-/

namespace Polynomial

/-- Evaluating the degree-`n` homogenization of `p` at `![1, 0]` gives the image of
`p.coeff n` in the evaluation algebra. -/
@[simp]
public theorem aeval_homogenize_one_zero {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (p : R[X]) (n : ℕ) :
    MvPolynomial.aeval (![1, 0] : Fin 2 → A) (p.homogenize n) = algebraMap R A (p.coeff n) := by
  rw [homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  · rintro ⟨k, l⟩ hkl hne
    have hl : l ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hkl)
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, hl]
  · simp

end Polynomial
