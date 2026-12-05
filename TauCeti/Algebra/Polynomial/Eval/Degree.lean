/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial evaluation and degree

Substituting `C q * X` for the variable of the monomial `a Xⁿ` multiplies its coefficient by `qⁿ`.
This is the monomial case of Mathlib's `Polynomial.comp_C_mul_X_coeff`, stated as an equality of
polynomials so that it can be used to rewrite monomials directly.

Equality of weighted power sums through degree `n - 1` also implies equality of weighted
evaluations of any polynomial of natural degree less than `n`.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- Rescaling the variable of a monomial: `(a Xⁿ)(qX) = a qⁿ Xⁿ`. -/
theorem monomial_comp_C_mul_X (q a : R) (n : ℕ) :
    (monomial n a).comp (C q * X) = monomial n (a * q ^ n) := by
  ext k
  simp only [comp_C_mul_X_coeff, coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

open Finset in
/-- If two weighted power sums `∑ᵢ cᵢ zᵢ ^ k` and `∑ⱼ dⱼ wⱼ ^ k` agree for every `k < n`, then
`∑ᵢ cᵢ f (zᵢ) = ∑ⱼ dⱼ f (wⱼ)` for every polynomial `f` of natural degree less than `n`. -/
theorem sum_mul_eval_eq_of_sum_mul_pow_eq {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] {z c : ι → R} {w d : κ → R} {n : ℕ}
    (h : ∀ k < n, ∑ i, c i * z i ^ k = ∑ j, d j * w j ^ k) {f : R[X]} (hf : f.natDegree < n) :
    ∑ i, c i * f.eval (z i) = ∑ j, d j * f.eval (w j) := by
  simp only [eval_eq_sum_range' hf, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset κ))]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [mul_left_comm (c _), mul_left_comm (d _), ← Finset.mul_sum,
    h k (Finset.mem_range.mp hk)]

end Polynomial
