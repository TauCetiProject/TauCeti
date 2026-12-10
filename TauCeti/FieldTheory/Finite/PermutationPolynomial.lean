/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.PermutationPolynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Permutation polynomials of a finite field

Let `K` be a finite field with `q` elements. The polynomial `X ^ q - X` vanishes on `K`, so a
polynomial `f` and its remainder modulo `X ^ q - X` define the same map `K → K`. In particular `f`
is a permutation polynomial of `K` exactly when its remainder is.

## Main statements

* `Polynomial.eval_modByMonic_X_pow_card_sub_X`: `f %ₘ (X ^ q - X)` and `f` take the same values
  on `K`.
* `Polynomial.isPermutationPolynomial_modByMonic_iff`: `f` is a permutation polynomial of `K`
  exactly when `f %ₘ (X ^ q - X)` is.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997: Lemma 7.2, p. 348.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] [Finite K]

/-- Over a finite field `K` with `q` elements, the remainder of `f` modulo `X ^ q - X` takes the
same values as `f`. -/
@[simp]
theorem eval_modByMonic_X_pow_card_sub_X (f : K[X]) (c : K) :
    (f %ₘ (X ^ Nat.card K - X)).eval c = f.eval c := by
  have := Fintype.ofFinite K
  have hc : (X ^ Nat.card K - X : K[X]).eval c = 0 := by
    rw [eval_sub, eval_pow, eval_X, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
  rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, hc, zero_mul, sub_zero]

/-- Over a finite field `K` with `q` elements, `f` is a permutation polynomial exactly when its
remainder modulo `X ^ q - X` is. -/
theorem isPermutationPolynomial_modByMonic_iff {f : K[X]} :
    IsPermutationPolynomial (f %ₘ (X ^ Nat.card K - X)) ↔ IsPermutationPolynomial f := by
  simp only [isPermutationPolynomial_iff, eval_modByMonic_X_pow_card_sub_X]

end Polynomial
