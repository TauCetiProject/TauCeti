/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Ring.Subsemiring.Defs

/-!
# Values of polynomials in subsemirings and submodules

A polynomial with coefficients in a subsemiring takes values in that subsemiring at the points of
the subsemiring. These are the one-variable counterparts of Mathlib's `MvPolynomial.eval₂_mem` and
`MvPolynomial.eval_mem`; the subsemiring can be any `SubsemiringClass` object, such as a subring or
a subalgebra.

## Main results

* `Polynomial.eval₂_mem`: if `x` and the images under `f` of the coefficients of `p` lie in `s`,
  then so does `p.eval₂ f x`.
* `Polynomial.eval_mem`: if `x` and the coefficients of `p` lie in `s`, then so does `p.eval x`.
* `Polynomial.eval_derivative_mem`: under the same hypotheses, so does `p.derivative.eval x`.
* `Submodule.aeval_mem_of_pow_mem`: a submodule containing the powers of an algebra element
  indexed by the support of a polynomial contains its evaluation.
-/

public section

namespace Polynomial

variable {S subS : Type*} [Semiring S] [SetLike subS S] [SubsemiringClass subS S]

/-- If `x` and the images under `f` of the coefficients of `p` lie in a subsemiring `s`, then
`p.eval₂ f x` lies in `s`. -/
theorem eval₂_mem {R : Type*} [Semiring R] {f : R →+* S} {p : R[X]} {s : subS}
    (hs : ∀ i ∈ p.support, f (p.coeff i) ∈ s) {x : S} (hx : x ∈ s) : p.eval₂ f x ∈ s := by
  rw [eval₂_eq_sum]
  exact sum_mem fun i hi ↦ mul_mem (hs i hi) (pow_mem hx i)

/-- If `x` and the coefficients of `p` lie in a subsemiring `s`, then `p.eval x` lies in `s`. -/
theorem eval_mem {p : S[X]} {s : subS} (hs : ∀ i ∈ p.support, p.coeff i ∈ s) {x : S}
    (hx : x ∈ s) : p.eval x ∈ s :=
  eval₂_mem hs hx

/-- If `x` and the coefficients of `p` lie in a subsemiring `s`, then the value of the derivative of
`p` at `x` lies in `s`. -/
theorem eval_derivative_mem {p : S[X]} {s : subS} (hs : ∀ i ∈ p.support, p.coeff i ∈ s) {x : S}
    (hx : x ∈ s) : p.derivative.eval x ∈ s := by
  refine eval_mem (fun i hi ↦ ?_) hx
  rw [mem_support_iff, coeff_derivative] at hi
  rw [coeff_derivative]
  exact mul_mem (hs _ (mem_support_iff.mpr (left_ne_zero_of_mul hi)))
    (add_mem (natCast_mem s i) (one_mem s))

end Polynomial

/-- If a submodule contains the powers of `x` indexed by the support of `p`, it contains
the value of `p` at `x`. -/
theorem Submodule.aeval_mem_of_pow_mem {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (M : Submodule R A) {x : A} (p : Polynomial R) (h : ∀ n ∈ p.support, x ^ n ∈ M) :
    Polynomial.aeval x p ∈ M := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp_rw [← Algebra.smul_def]
  exact M.sum_smul_mem _ h
