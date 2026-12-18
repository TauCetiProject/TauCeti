/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Integer models of polynomials

A polynomial `p` in the variables `σ` with coefficients in a commutative ring `R` is the image of
an integer polynomial `p₀` in the variables `σ ⊕ R` under the substitution that sends `Sum.inl i`
to `X i` and `Sum.inr r` to the constant `C r`: the variable `Sum.inr r` stands for the
coefficient `r`. The value of `p`, with its coefficients mapped along a ring homomorphism
`f : R →+* S`, at a point `y : σ → S` is the value of `p₀` at `Sum.elim y f`.

Integer models make statements about polynomials with coefficients in a fixed ring accessible to
constructions that only handle integer polynomials, with the coefficients as extra variables.

## Main results

* `MvPolynomial.exists_aeval_X_C_eq`: every polynomial has an integer model.
* `MvPolynomial.eval_map_aeval_X_C`: evaluation of the polynomial with integer model `p₀`.
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- A polynomial with coefficients in a commutative ring `R` is the image of an integer
polynomial in the variables `σ ⊕ R` under the substitution of `X i` for `Sum.inl i` and of the
constant `C r` for `Sum.inr r`: the variable `Sum.inr r` stands for the coefficient `r`. -/
theorem exists_aeval_X_C_eq (p : MvPolynomial σ R) :
    ∃ p₀ : MvPolynomial (σ ⊕ R) ℤ, aeval (Sum.elim X C) p₀ = p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨X (Sum.inr r), by simp⟩
  | add p q hp hq =>
    obtain ⟨p₀, rfl⟩ := hp
    obtain ⟨q₀, rfl⟩ := hq
    exact ⟨p₀ + q₀, by simp⟩
  | mul_X p i hp =>
    obtain ⟨p₀, rfl⟩ := hp
    exact ⟨p₀ * X (Sum.inl i), by simp⟩

/-- The polynomial with integer model `p₀`, with coefficients mapped along a ring homomorphism
`f : R →+* S` and evaluated at `y : σ → S`, is `p₀` evaluated at `Sum.elim y f`. For `f` the
identity this is the evaluation of the polynomial itself at a point of `R`. -/
theorem eval_map_aeval_X_C (f : R →+* S) (p₀ : MvPolynomial (σ ⊕ R) ℤ) (y : σ → S) :
    eval y ((aeval (Sum.elim X C) p₀).map f) = aeval (Sum.elim y f) p₀ := by
  induction p₀ using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    rcases i with i | r <;> simp

end MvPolynomial
