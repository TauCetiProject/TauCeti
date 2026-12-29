/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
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
* `Submodule.eval_comp_mem_of_pow_mem`: a submodule containing the powers of a function indexed by
  the support of a polynomial contains its pointwise evaluation.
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

/-- To evaluate `p` pointwise in a submodule, it suffices to have the powers of `f` indexed
by the support of `p`. -/
theorem Submodule.eval_comp_mem_of_pow_mem {R X : Type*} [Semiring R]
    (M : Submodule R (X → R)) {f : X → R} (p : Polynomial R)
    (hf : ∀ n ∈ p.support, (fun x => f x ^ n) ∈ M) : (fun x => p.eval (f x)) ∈ M := by
  have hp : (fun x => p.eval (f x)) =
      ∑ n ∈ p.support, p.coeff n • (fun x => f x ^ n) := by
    funext x
    simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [hp]
  exact M.sum_smul_mem _ hf
