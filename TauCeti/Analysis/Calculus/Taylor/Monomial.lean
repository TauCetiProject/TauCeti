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

The Taylor polynomial `TauCeti.taylorPolynomial` commutes with composition on the right by a
continuous linear map (`TauCeti.taylorPolynomial_comp_clm`), and the Taylor polynomial of degree
`m` of `t ↦ t ^ r` on `ℝ`, centred at `s`, is the truncation
`∑_{k ≤ m} (r choose k) s ^ (r - k) (t - s) ^ k` of the binomial expansion of
`t ^ r = (s + (t - s)) ^ r` (`TauCeti.taylorPolynomial_pow`). Together they give the Taylor
polynomials of the monomials `x ↦ (L x) ^ r` for a linear form `L`
(`TauCeti.taylorPolynomial_clm_pow`), which is what explicit computations of averaged Taylor
polynomials of monomials, as in Brenner–Scott, Chapter 4, start from.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.1.
-/

public section

open scoped Nat

namespace TauCeti

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Taylor polynomial of `g ∘ L`, for a continuous linear map `L` and a `C^m` function `g`, is
the Taylor polynomial of `g` centred at `L y`, evaluated at `L x`. -/
theorem taylorPolynomial_comp_clm {m : ℕ} {g : E' → F} (hg : ContDiff ℝ m g) (L : E →L[ℝ] E')
    (y x : E) :
    taylorPolynomial m (g ∘ L) y x = taylorPolynomial m g (L y) (L x) := by
  simp only [taylorPolynomial_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [L.iteratedFDeriv_comp_right hg y
    (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simp [map_sub]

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
theorem taylorPolynomial_clm_pow (m r : ℕ) (L : E →L[ℝ] ℝ) (y x : E) :
    taylorPolynomial m (fun z ↦ L z ^ r) y x =
      ∑ k ∈ Finset.range (m + 1), (r.choose k : ℝ) * L y ^ (r - k) * (L x - L y) ^ k := by
  rw [← taylorPolynomial_pow]
  exact taylorPolynomial_comp_clm (g := (· ^ r)) (contDiff_id.pow r) L y x

end TauCeti
