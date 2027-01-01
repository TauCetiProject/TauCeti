/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Values of multivariate polynomials on the coordinate axes

At the point with `i`-th coordinate `1` and all others `0`, only the powers of the variable `X i`
contribute to the value of a polynomial, each by its coefficient. This file treats the case in which
one power occurs at most.

## Main results

* `MvPolynomial.eval_single_one_eq_coeff`: if no power of `X i` other than `X i ^ d` occurs in a
  polynomial, its value at that point is the coefficient of `X i ^ d`. For a homogeneous polynomial
  this is `MvPolynomial.IsHomogeneous.coeff_single_eq_eval`, from which it follows.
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
  -- The value of the homogeneous component of degree `n` is the coefficient of `X i ^ n`.
  have h (n : ℕ) : eval (Pi.single i 1) (homogeneousComponent n f) =
      f.coeff (Finsupp.single i n) := by
    rw [← (homogeneousComponent_isHomogeneous n f).coeff_single_eq_eval, coeff_homogeneousComponent,
      Finsupp.degree_single, ite_eq_left rfl]
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, Finset.sum_congr rfl fun n _ ↦ h n, Finset.sum_eq_single d]
  · exact fun n _ hn ↦ notMem_support_iff.mp fun hs ↦ hn (hf n hs)
  · intro hd
    refine coeff_eq_zero_of_totalDegree_lt ?_
    rw [← Finsupp.degree_apply, Finsupp.degree_single]
    simpa using hd

end MvPolynomial
