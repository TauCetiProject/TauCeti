/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Permutation polynomials

A polynomial `f` over a semiring `R` is a *permutation polynomial* when the map `c ↦ f(c)` is a
bijection of `R`. This file gives the definition and its basic properties over a general ring.
The criteria over a finite field are in `TauCeti.FieldTheory.Finite.PermutationPolynomial`.

## Main definitions

* `Polynomial.IsPermutationPolynomial`: `c ↦ f(c)` is a bijection of `R`.

## Main statements

* `Polynomial.IsPermutationPolynomial.comp`: a composition of permutation polynomials is a
  permutation polynomial.
* `Polynomial.isPermutationPolynomial_X`: `X` is a permutation polynomial.
* `Polynomial.isPermutationPolynomial_of_natDegree_le_one`: over a ring, `a X + b` with `a` a unit
  is a permutation polynomial.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997: Theorem 7.8(i), p. 351.
-/

public section

namespace Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- A polynomial `f` over `R` is a *permutation polynomial* when `c ↦ f(c)` is a bijection of
`R`. -/
def IsPermutationPolynomial (f : R[X]) : Prop :=
  Function.Bijective fun c : R ↦ f.eval c

/-- Unfolding lemma for `Polynomial.IsPermutationPolynomial`. -/
theorem isPermutationPolynomial_iff {f : R[X]} :
    IsPermutationPolynomial f ↔ Function.Bijective fun c : R ↦ f.eval c :=
  Iff.rfl

/-- `X` is a permutation polynomial. -/
@[simp]
theorem isPermutationPolynomial_X : IsPermutationPolynomial (X : R[X]) := by
  simp only [isPermutationPolynomial_iff, eval_X]
  exact Function.bijective_id

end Semiring

/-- A composition of permutation polynomials is a permutation polynomial. -/
theorem IsPermutationPolynomial.comp [CommSemiring R] {f g : R[X]}
    (hf : IsPermutationPolynomial f) (hg : IsPermutationPolynomial g) :
    IsPermutationPolynomial (f.comp g) := by
  have h : (fun c : R ↦ (f.comp g).eval c) = (fun c ↦ f.eval c) ∘ fun c ↦ g.eval c := by
    funext c
    exact eval_comp
  rw [isPermutationPolynomial_iff, h]
  exact (isPermutationPolynomial_iff.1 hf).comp (isPermutationPolynomial_iff.1 hg)

/-- Over a ring, a polynomial `a X + b` of degree at most one whose coefficient `a` of `X` is a
unit is a permutation polynomial. -/
theorem isPermutationPolynomial_of_natDegree_le_one [Ring R] {f : R[X]} (hf : f.natDegree ≤ 1)
    (hu : IsUnit (f.coeff 1)) : IsPermutationPolynomial f := by
  have h : (fun c : R ↦ f.eval c) = fun c ↦ f.coeff 1 * c + f.coeff 0 := by
    funext c
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hf]
    simp
  rw [isPermutationPolynomial_iff, h]
  refine ⟨fun c d hcd ↦ hu.mul_left_cancel (add_right_cancel hcd), fun y ↦ ?_⟩
  refine ⟨↑hu.unit⁻¹ * (y - f.coeff 0), ?_⟩
  simp only [← mul_assoc, hu.mul_val_inv, one_mul, sub_add_cancel]

end Polynomial
