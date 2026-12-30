/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Defs

/-!
# Values of polynomials in subsemirings

A polynomial with coefficients in a subsemiring takes values in that subsemiring at the points of
the subsemiring. These are the one-variable counterparts of Mathlib's `MvPolynomial.eval₂_mem` and
`MvPolynomial.eval_mem`; the subsemiring can be any `SubsemiringClass` object, such as a subring or
a subalgebra.

## Main results

* `Polynomial.eval₂_mem`: if `x` and the images under `f` of the coefficients of `p` lie in `s`,
  then so does `p.eval₂ f x`.
* `Polynomial.eval_mem`: if `x` and the coefficients of `p` lie in `s`, then so does `p.eval x`.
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

end Polynomial
