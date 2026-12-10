/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The product of two `₀F₁` functions as a `₂F₃` function

For the regularized functions `𝐅(; b; z) = ₀F₁(; b; z) / Γ(b)` of `Complex.regularizedHGFun`, the
product of two `₀F₁` functions of the same argument is a `₂F₃` function of four times the
argument,

`𝐅(; a; z) 𝐅(; b; z) = Γ(a + b - 1) 𝐅((a + b)/2, (a + b - 1)/2; a, b, a + b - 1; 4z)`,

for all complex `z` and all `a`, `b` such that `a + b - 1` is not a nonpositive integer
(DLMF 16.12.1, in regularized form). No condition on `a` or on `b` separately is needed: at the
nonpositive integers both sides are given by the same everywhere convergent series. At
`a + b - 1 = -k` the right-hand side is `0`, by Mathlib's value `Γ(-k) = 0`, and the identity
fails in general.

The coefficient of `zⁿ` in the product is `(a + b + n - 1)ₙ / (n! Γ(a + n) Γ(b + n))`, by the
Chu–Vandermonde sum (`Complex.hasSum_regularizedHGFun_zero_singleton_mul`); the duplication
formula `(c)₂ₙ = 4ⁿ (c/2)ₙ ((c + 1)/2)ₙ` and `Γ(c + n) = (c)ₙ Γ(c)` for `c = a + b - 1` identify
it with the coefficient of the right-hand side.

## Main results

* `Complex.regularizedHGFun_zero_singleton_mul`: the product formula.

## References

* [NIST Digital Library of Mathematical Functions, 16.12.1](https://dlmf.nist.gov/16.12.E1)

The reduction to a coefficient identity follows the proof of the classical form of the formula
in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/GeneralizedHypergeometric/Transformations.lean`, theorem
`generalizedHypergeometric_0F1_product`.
-/

public section

open scoped Nat

namespace Complex

/-- For `a + b - 1` off the nonpositive integers, `Γ(a + b - 1) 4ⁿ` times the `n`th coefficient
of `𝐅((a + b)/2, (a + b - 1)/2; a, b, a + b - 1; ·)` is the `n`th coefficient
`(a + b + n - 1)ₙ / (n! Γ(a + n) Γ(b + n))` of the product `𝐅(; a; ·) 𝐅(; b; ·)`. -/
private theorem Gamma_mul_regularizedHGFunCoeff_mul_four_pow {a b : ℂ}
    (h : ∀ k : ℕ, a + b - 1 ≠ -k) (n : ℕ) :
    Gamma (a + b - 1) *
        (regularizedHGFunCoeff {(a + b) / 2, (a + b - 1) / 2} {a, b, a + b - 1} n * 4 ^ n) =
      (ascPochhammer ℂ n).eval (a + b + n - 1) / (n ! * Gamma (a + n) * Gamma (b + n)) := by
  have hΓ : Gamma (a + b - 1 + n) = (ascPochhammer ℂ n).eval (a + b - 1) * Gamma (a + b - 1) :=
    Gamma_add_natCast_eq_ascPochhammer_eval_mul h n
  have hΓ0 : Gamma (a + b - 1) ≠ 0 := Gamma_ne_zero h
  have hp0 : (ascPochhammer ℂ n).eval (a + b - 1) ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero h n
  have hdup := TauCeti.ascPochhammer_eval_two_mul ((a + b - 1) / 2) n
  rw [show 2 * ((a + b - 1) / 2) = a + b - 1 by ring,
    show (a + b - 1) / 2 + 1 / 2 = (a + b) / 2 by ring, two_mul,
    TauCeti.ascPochhammer_add_eval] at hdup
  have key : Gamma (a + b - 1) * ((ascPochhammer ℂ n).eval ((a + b) / 2) *
      (ascPochhammer ℂ n).eval ((a + b - 1) / 2) * 4 ^ n) / Gamma (a + b - 1 + n) =
      (ascPochhammer ℂ n).eval (a + b + n - 1) := by
    rw [hΓ, show a + b + n - 1 = a + b - 1 + n by ring, div_eq_iff (mul_ne_zero hp0 hΓ0)]
    linear_combination -Gamma (a + b - 1) * hdup
  rw [← key]
  simp only [regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  ring

/-- **The product of two `₀F₁` functions** (DLMF 16.12.1, in regularized form): for all complex
`z` and all `a`, `b` such that `a + b - 1` is not a nonpositive integer,
`𝐅(; a; z) 𝐅(; b; z) = Γ(a + b - 1) 𝐅((a + b)/2, (a + b - 1)/2; a, b, a + b - 1; 4z)`. -/
theorem regularizedHGFun_zero_singleton_mul (a b : ℂ) (h : ∀ k : ℕ, a + b - 1 ≠ -k) (z : ℂ) :
    regularizedHGFun 0 {a} z * regularizedHGFun 0 {b} z =
      Gamma (a + b - 1) *
        regularizedHGFun {(a + b) / 2, (a + b - 1) / 2} {a, b, a + b - 1} (4 * z) := by
  refine (hasSum_regularizedHGFun_zero_singleton_mul a b z).unique ?_
  convert (hasSum_regularizedHGFun (a := {(a + b) / 2, (a + b - 1) / 2})
    (b := {a, b, a + b - 1}) (by simp) (4 * z)).mul_left (Gamma (a + b - 1)) using 1
  funext n
  rw [← Gamma_mul_regularizedHGFunCoeff_mul_four_pow h n, mul_pow]
  ring

end Complex
