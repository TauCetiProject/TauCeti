/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor polynomials of powers of a linear form

The Taylor polynomial of degree `m` of `t ↦ t ^ r` on `ℝ`, centred at `s`, is the truncation
`∑_{k ≤ m} (r choose k) s ^ (r - k) (t - s) ^ k` of the binomial expansion of
`t ^ r = (s + (t - s)) ^ r` (`TauCeti.taylorPolynomial_pow`). Composing with a continuous linear
form `L` gives the Taylor polynomials of `x ↦ (L x) ^ r`
(`TauCeti.taylorPolynomial_continuousLinearMap_pow`), from which explicit computations of averaged
Taylor polynomials of monomials, as in Brenner–Scott, Chapter 4, start.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.1.
-/

public section

open scoped Nat

namespace TauCeti

/-- The Taylor polynomial of degree `m` of `t ↦ t ^ r` centred at `s` is the truncated binomial
expansion `∑_{k ≤ m} (r choose k) s ^ (r - k) (t - s) ^ k`. -/
theorem taylorPolynomial_pow (m r : ℕ) (s t : ℝ) :
    taylorPolynomial m (· ^ r) s t =
      ∑ k ∈ Finset.range (m + 1), (r.choose k : ℝ) * s ^ (r - k) * (t - s) ^ k := by
  rw [taylorPolynomial_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_pow,
    Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
  field_simp

/-- The Taylor polynomial of degree `m` of `x ↦ (L x) ^ r`, for a continuous linear form `L`, is
`x ↦ ∑_{k ≤ m} (r choose k) (L y) ^ (r - k) (L x - L y) ^ k`. -/
theorem taylorPolynomial_continuousLinearMap_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m r : ℕ) (L : E →L[ℝ] ℝ) (y x : E) :
    taylorPolynomial m (fun z ↦ L z ^ r) y x =
      ∑ k ∈ Finset.range (m + 1), (r.choose k : ℝ) * L y ^ (r - k) * (L x - L y) ^ k := by
  rw [← taylorPolynomial_pow]
  exact taylorPolynomial_comp_continuousLinearMap (g := (· ^ r)) L (contDiff_id.pow r).contDiffAt x

end TauCeti
