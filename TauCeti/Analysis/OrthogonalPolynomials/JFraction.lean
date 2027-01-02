/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.JFraction
public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import TauCeti.Algebra.Polynomial.Div
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence.Functional

/-!
# The J-fraction of a measure and its Gauss rules

Let `μ` be a measure on `ℝ` with finite moments whose support has at least `n` points, with monic
orthogonal polynomials `p_n = monic μ n` and recurrence coefficients `α = alpha μ`, `β = beta μ`.
The `n`-point Gauss measure of `μ` has the nodes `x_i = zeros μ n i` and the weights
`w_i = christoffelNumber μ n i`. Its Stieltjes transform is a convergent of the J-fraction of the
recurrence:

  `Σ_i w_i / (z - x_i) = μ(ℝ) F_n(z)`,  `F_n(z)` the `n`-th convergent of
  `1 / (z - α_0 - β_1 / (z - α_1 - β_2 / (z - α_2 - ⋯)))`,

for every `z` with `p_n(z) ≠ 0`. If the support has exactly `n` points, the Gauss measure is `μ`,
so the J-fraction of a finitely supported measure terminates in its Stieltjes transform:
`∫ (z - x)⁻¹ dμ = μ(ℝ) F_n(z)`. The left side is the negative of `MeasureTheory.resolventTransform`
(`MeasureTheory.resolventTransform_eq_neg_integral_inv_sub`).

Both sides are quotients by `p_n(z)`, and the numerators agree as polynomials: with the corecursive
polynomial `p_n^{(0)}`,

  `Σ_i w_i p_n / (X - x_i) = μ(ℝ) p_n^{(0)}`.

At a real `y` the left side is the Gauss rule for `x ↦ (p_n(x) - p_n(y)) / (x - y)`, a polynomial
of degree less than `n`, so it is the integral of this divided difference, and that integral
satisfies the recurrence of `μ(ℝ) p_n^{(0)}(y)` because `∫ p_j dμ = 0` for `j ≥ 1`.

Orthogonality measures, whose support is infinite, satisfy the hypothesis on the support for every
`n`; measures with finite support, such as the spectral measure of a Hermitian matrix at a vector,
satisfy it for `n` up to the number of points of the support.

## Main results

* `TauCeti.OrthogonalPolynomials.integral_eval_monic_divByMonic_of_le_encard`:
  `∫ (p_n(x) - p_n(y)) / (x - y) dμ(x) = μ(ℝ) p_n^{(0)}(y)`.
* `TauCeti.OrthogonalPolynomials.sum_christoffelNumber_mul_divByMonic_of_le_encard`:
  `Σ_i w_i p_n / (X - x_i) = μ(ℝ) p_n^{(0)}`.
* `TauCeti.OrthogonalPolynomials.convs_jFraction_eq_aeval_div_aeval_of_le_encard`:
  `F_n(z) = p_n^{(0)}(z) / p_n(z)`.
* `TauCeti.OrthogonalPolynomials.sum_christoffelNumber_div_eq_convs_of_le_encard`: the partial
  fraction expansion of the `n`-th convergent of the J-fraction, over any field containing `ℝ`.
* `TauCeti.OrthogonalPolynomials.integral_inv_sub_gaussMeasure_eq_convs_of_le_encard`: the same
  for the Stieltjes transform of the Gauss measure.
* `TauCeti.OrthogonalPolynomials.integral_inv_sub_eq_convs_of_encard_eq`: the Stieltjes transform
  of a measure with exactly `n` points in its support is `μ(ℝ) F_n`.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. III,
  Theorem 4.3, p. 88.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.3.2, p. 27.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.47, p. 23.
* *NIST Digital Library of Mathematical Functions*, 18.2.33–18.2.36.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
include hint

/-- **The corecursive polynomials as integrals** (Ismail, Theorem 2.3.2; DLMF 18.2.33). If `μ` has
finite moments and its support has at least `n` points, the integral of the polynomial
`x ↦ (p_n(x) - p_n(y)) / (x - y)`, the quotient of `p_n = monic μ n` by `X - y`, is `μ(ℝ)` times
the value at `y` of the corecursive polynomial `p_n^{(0)}` of the recurrence of `μ`. -/
theorem integral_eval_monic_divByMonic_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (y : ℝ) :
    ∫ x, (monic μ n /ₘ (X - C y)).eval x ∂μ =
      μ.real Set.univ * (corecursive (alpha μ) (beta μ) n).eval y := by
  rw [integral_eval_eq_rieszFunctional_moment hint, monic_eq_monicThreeTerm_of_le_encard hint hn,
    apply_monicThreeTerm_divByMonic_X_sub_C _ fun j hj hjn ↦ ?_,
    ← integral_eval_eq_rieszFunctional_moment hint]
  · simp
  · rw [← monic_eq_monicThreeTerm_of_le_encard hint ((Nat.cast_le.2 hjn.le).trans hn),
      ← mul_one (monic μ j), ← pairing_eq_rieszFunctional_moment hint,
      pairing_monic_eq_zero hint (by simpa using hj)]

/-- **The numerator of the Gauss rule.** If `μ` has finite moments and its support has at least `n`
points, the polynomials `p_n / (X - x_i)`, weighted by the Christoffel numbers `w_i` of the zeros
`x_i` of `p_n = monic μ n`, add up to `μ(ℝ)` times the corecursive polynomial `p_n^{(0)}` of the
recurrence of `μ`. -/
theorem sum_christoffelNumber_mul_divByMonic_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    ∑ i, C (christoffelNumber μ n i) * (monic μ n /ₘ (X - C (zeros μ n i))) =
      C (μ.real Set.univ) * corecursive (alpha μ) (beta μ) n := by
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp
  refine Polynomial.funext fun y ↦ ?_
  have hdeg : (monic μ n /ₘ (X - C y)).natDegree < 2 * n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C y), natDegree_monic]
    omega
  rw [eval_mul, eval_C, ← integral_eval_monic_divByMonic_of_le_encard hint hn,
    integral_eq_sum_christoffelNumber_of_le_encard hint hn hdeg, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [eval_mul, eval_C, eval_divByMonic_X_sub_C_comm]

/-- **The convergents of the J-fraction as quotients of polynomials.** If `μ` has finite moments and
its support has at least `n` points, then at every point `z` of a field containing `ℝ` the `n`-th
convergent of the J-fraction of the recurrence coefficients of `μ` is `p_n^{(0)}(z) / p_n(z)`, the
quotient of the corecursive polynomial and `p_n = monic μ n`. -/
theorem convs_jFraction_eq_aeval_div_aeval_of_le_encard {K : Type*} [Field K] [Algebra ℝ K] {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (z : K) :
    (jFraction (fun k ↦ algebraMap ℝ K (alpha μ k)) (fun k ↦ algebraMap ℝ K (beta μ k)) z).convs n =
      aeval z (corecursive (alpha μ) (beta μ) n) / aeval z (monic μ n) := by
  rw [convs_jFraction, monic_eq_monicThreeTerm_of_le_encard hint hn, aeval_def, eval₂_eq_eval_map,
    map_corecursive, aeval_def, eval₂_eq_eval_map, map_monicThreeTerm]
  simp only [Function.comp_def]

/-- **The convergents of the J-fraction as partial fractions** (Chihara, Ch. III, Theorem 4.3;
Gautschi, Theorem 1.47; DLMF 18.2.35–18.2.36). If `μ` has finite moments and its support has at
least `n` points, then at every point `z` of a field containing `ℝ` with `p_n(z) ≠ 0`, the sum
`Σ_i w_i / (z - x_i)` over the nodes and weights of the `n`-point Gauss rule is `μ(ℝ)` times the
`n`-th convergent of the J-fraction of the recurrence coefficients of `μ`. -/
theorem sum_christoffelNumber_div_eq_convs_of_le_encard {K : Type*} [Field K] [Algebra ℝ K] {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {z : K} (hz : aeval z (monic μ n) ≠ 0) :
    ∑ i, algebraMap ℝ K (christoffelNumber μ n i) / (z - algebraMap ℝ K (zeros μ n i)) =
      algebraMap ℝ K (μ.real Set.univ) *
        (jFraction (fun k ↦ algebraMap ℝ K (alpha μ k)) (fun k ↦ algebraMap ℝ K (beta μ k))
          z).convs n := by
  have h := congrArg (aeval z) (sum_christoffelNumber_mul_divByMonic_of_le_encard hint hn)
  simp only [map_sum, map_mul, aeval_C] at h
  rw [convs_jFraction_eq_aeval_div_aeval_of_le_encard hint hn, ← mul_div_assoc, ← h,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzi : z - algebraMap ℝ K (zeros μ n i) ≠ 0 := fun h0 ↦
    hz ((aeval_monic_eq_zero_iff_of_le_encard hint hn).2 ⟨i, (sub_eq_zero.1 h0).symm⟩)
  -- `p_n(z) = (z - x_i) (p_n / (X - x_i))(z)`
  have hdiv := congrArg (aeval z)
    (mul_divByMonic_eq_iff_isRoot.2 (eval_monic_zeros_of_le_encard hint hn i))
  rw [map_mul, map_sub, aeval_X, aeval_C] at hdiv
  rw [div_eq_div_iff hzi hz, ← hdiv]
  ring

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The Stieltjes transform of the Gauss measure is a convergent of the J-fraction.** If `μ` has
finite moments and its support has at least `n` points, then `∫ (z - x)⁻¹ d(Σ_i w_i δ_{x_i})(x)` is
`μ(ℝ)` times the `n`-th convergent at `z` of the J-fraction of the recurrence coefficients of `μ`,
for every real or complex `z` with `p_n(z) ≠ 0`. -/
theorem integral_inv_sub_gaussMeasure_eq_convs_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {z : 𝕜} (hz : aeval z (monic μ n) ≠ 0) :
    ∫ x : ℝ, (z - (x : 𝕜))⁻¹ ∂gaussMeasure μ n =
      (μ.real Set.univ : 𝕜) *
        (jFraction (fun k ↦ (alpha μ k : 𝕜)) (fun k ↦ (beta μ k : 𝕜)) z).convs n := by
  rw [integral_gaussMeasure_of_le_encard hint hn]
  simpa only [RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul, div_eq_mul_inv] using
    sum_christoffelNumber_div_eq_convs_of_le_encard hint hn hz

/-- **The J-fraction of a finitely supported measure terminates in its Stieltjes transform.** If
`μ` has finite moments and its support has exactly `n` points, then `∫ (z - x)⁻¹ dμ(x)` is `μ(ℝ)`
times the `n`-th convergent at `z` of the J-fraction of the recurrence coefficients of `μ`, for
every real or complex `z` with `p_n(z) ≠ 0`, that is outside the support. -/
theorem integral_inv_sub_eq_convs_of_encard_eq {n : ℕ} (hn : μ.support.encard = n) {z : 𝕜}
    (hz : aeval z (monic μ n) ≠ 0) :
    ∫ x : ℝ, (z - (x : 𝕜))⁻¹ ∂μ =
      (μ.real Set.univ : 𝕜) *
        (jFraction (fun k ↦ (alpha μ k : 𝕜)) (fun k ↦ (beta μ k : 𝕜)) z).convs n := by
  conv_lhs => rw [← gaussMeasure_eq_self_of_encard_eq hint hn]
  exact integral_inv_sub_gaussMeasure_eq_convs_of_le_encard hint hn.ge hz

end TauCeti.OrthogonalPolynomials
