/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Sums of polynomial values over a finite field, with coefficients in a larger ring

Let `F` be a finite field with `q` elements. Mathlib's `MvPolynomial.sum_eval_eq_zero`, the main
step of the Chevalley–Warning theorem, says that a polynomial over `F` in `n` variables of total
degree less than `(q - 1) n` has values on `Fⁿ` summing to zero. This file states the same for
polynomials with coefficients in a commutative ring `R` receiving a ring homomorphism from `F`,
summing over the points with coordinates in `F`. It is what makes pairings between functions on `Fⁿ`
and forms over an extension of `F` vanish in low degree.

## Main results

* `MvPolynomial.sum_eval_comp_eq_zero`: the values of a polynomial of total degree less than
  `(q - 1) n` at the points with coordinates in `F` sum to zero.
-/

public section

/-- **The values of a polynomial of low degree over a finite field sum to zero.** Let `F` be a
finite field with `q` elements and `φ : F →+* R` a ring homomorphism. If a polynomial over `R` in
the variables `σ` has total degree less than `(q - 1) * #σ`, then its values at the points of
`F ^ σ` sum to zero. The case `φ = id` is `MvPolynomial.sum_eval_eq_zero`. -/
theorem MvPolynomial.sum_eval_comp_eq_zero {F R σ : Type*} [Field F] [Fintype F] [Fintype σ]
    [DecidableEq σ] [CommRing R] (φ : F →+* R) (f : MvPolynomial σ R)
    (hf : f.totalDegree < (Fintype.card F - 1) * Fintype.card σ) :
    ∑ x : σ → F, eval (φ ∘ x) f = 0 := by
  simp_rw [eval_eq', Finset.sum_comm (s := Finset.univ) (t := f.support), ← Finset.mul_sum]
  refine Finset.sum_eq_zero fun d hd ↦ mul_eq_zero_of_right _ ?_
  have h := MvPolynomial.sum_eval_eq_zero (monomial d (1 : F)) <|
    ((totalDegree_monomial_le d 1).trans (le_totalDegree hd)).trans_lt hf
  have h' := congrArg φ h
  simpa [eval_monomial, Finsupp.prod_fintype] using h'
