/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Values of multivariate polynomials on the coordinate axes

At the point with `i`-th coordinate `1` and all others `0`, only the powers of the variable `X i`
contribute to the value of a polynomial, each by its coefficient. This file treats the case in which
one power occurs at most.

## Main results

* `MvPolynomial.eval_single_one_eq_coeff`: if no power of `X i` other than `X i ^ d` occurs in a
  polynomial, its value at that point is the coefficient of `X i ^ d`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] [DecidableEq σ]

/-- If no power of the variable `X i` other than `X i ^ d` occurs in the polynomial `f`, then the
value of `f` at the point with `i`-th coordinate `1` and all others `0` is the coefficient of
`X i ^ d`. -/
theorem eval_single_one_eq_coeff {f : MvPolynomial σ R} {i : σ} {d : ℕ}
    (hf : ∀ n, Finsupp.single i n ∈ f.support → n = d) :
    eval (Pi.single i 1) f = f.coeff (Finsupp.single i d) := by
  rw [eval_eq, Finset.sum_eq_single (Finsupp.single i d)]
  · rw [Finset.prod_eq_one, mul_one]
    intro j hj
    obtain rfl : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    simp
  · intro s hs hsd
    -- A monomial which is not a power of `X i` contains another variable, whose value is zero.
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ s.support, j ≠ i := by
      by_contra! h
      have hsi : s = Finsupp.single i (s i) :=
        Finsupp.support_subset_singleton.mp fun j hj ↦ Finset.mem_singleton.mpr (h j hj)
      exact hsd (hsi.trans (congrArg _ (hf _ (hsi ▸ hs))))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hj ?_)
    rw [Pi.single_eq_of_ne hji, zero_pow (Finsupp.mem_support_iff.mp hj)]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

end MvPolynomial
