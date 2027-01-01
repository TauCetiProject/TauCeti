/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.Ring.SumsOfSquares
public import TauCeti.Algebra.MvPolynomial.Polya.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.MvPolynomial.Expand.SumsOfSquares

/-!
# Pólya's certificate for even positive definite forms

Let `f` be a real form of degree `d` in the variables `x_i`, `i ∈ σ`, and let `p` be a positive
even exponent. If the even form `f(x₁^p, …, xₙ^p)` (`expand p f`, which is
`aeval (fun i ↦ X i ^ p) f`) is positive away from the origin, then for every large `N` the form
`(x₁^p + ⋯ + xₙ^p)^N f(x₁^p, …, xₙ^p)` is a sum of squares
(`MvPolynomial.IsHomogeneous.eventually_isSumSq_sum_X_pow_pow_mul_expand`). For `p = 2` this is
Pólya's certificate for even positive definite forms.

Positivity of `expand p f` away from the origin is positivity of `f` at every nonzero point with
nonnegative coordinates (`MvPolynomial.forall_pos_eval_expand_iff`), in particular on the standard
simplex `{x | x_i ≥ 0, ∑ x_i = 1}`. By Pólya's theorem
(`MvPolynomial.IsHomogeneous.eventually_coeff_sum_X_pow_mul_pos`), for every large `N` the form
`(∑ x_i)^N f` has nonnegative coefficients. Its expansion `(∑ x_i^p)^N expand p f` is then a sum
of squares, because the expansion by an even exponent of a polynomial whose coefficients are sums
of squares is a sum of squares (`MvPolynomial.isSumSq_expand`).

Positivity of `expand p f` away from the origin is what makes `f` positive on the simplex. The
even nonnegative Motzkin form `x⁴y² + x²y⁴ − 3x²y²z² + z⁶ = expand 2 f` vanishes at `(1, 1, 1)`,
so `f = u²v + uv² − 3uvw + w³` vanishes at the point `(1/3, 1/3, 1/3)` of the simplex, and no
`(u + v + w)^N f` has all its coefficients of degree `N + 3` positive.

## Main results

* `MvPolynomial.IsHomogeneous.eventually_isSumSq_sum_X_pow_pow_mul_expand`: if, for a positive
  even `p`, the even real form `f(x₁^p, …, xₙ^p)` is positive away from the origin, then
  `(x₁^p + ⋯ + xₙ^p)^N f(x₁^p, …, xₙ^p)` is a sum of squares for every large `N`.

## References

* G. Pólya, *Über positive Darstellung von Polynomen*, Vierteljschr. Naturforsch. Ges. Zürich 73
  (1928), 141–145.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §6.
-/

public section

open Filter

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- **Pólya's certificate for even positive definite forms.** Let `f` be a real form and `p` a
positive even exponent. If the even form `expand p f = f(X₁ ^ p, …, Xₙ ^ p)` is positive at every
nonzero point, then for every large `N` the form `(∑ i, X i ^ p) ^ N * expand p f` is a sum of
squares. -/
theorem IsHomogeneous.eventually_isSumSq_sum_X_pow_pow_mul_expand {f : MvPolynomial σ ℝ}
    {d p : ℕ} (hf : f.IsHomogeneous d) (hp : Even p) (hp0 : p ≠ 0)
    (hpos : ∀ x : σ → ℝ, x ≠ 0 → 0 < eval x (expand p f)) :
    ∀ᶠ N in atTop, IsSumSq ((∑ i, X i ^ p) ^ N * expand p f) := by
  rw [forall_pos_eval_expand_iff hp hp0] at hpos
  have hsimplex (x : σ → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) : 0 < eval x f :=
    hpos x hx0 fun h ↦ by simp [h] at hx1
  filter_upwards [hf.eventually_coeff_sum_X_pow_mul_pos hsimplex] with N hN
  have hexp : (∑ i, X i ^ p : MvPolynomial σ ℝ) ^ N * expand p f =
      expand p ((∑ i, X i) ^ N * f) := by
    simp [map_sum]
  rw [hexp]
  refine isSumSq_expand hp fun β ↦ (IsSquare.of_nonneg ?_).isSumSq
  by_cases hβ : β.degree = N + d
  · exact (hN β hβ).le
  · have hhom : ((∑ i, X i : MvPolynomial σ ℝ) ^ N * f).IsHomogeneous (1 * N + d) :=
      ((IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_X ℝ i).pow N).mul hf
    rw [hhom.coeff_eq_zero (by rwa [one_mul])]

end MvPolynomial
