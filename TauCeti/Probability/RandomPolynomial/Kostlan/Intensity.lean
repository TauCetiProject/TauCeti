/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.RandomPolynomial.ZeroGram
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The zero intensity of Kostlan polynomials

A Kostlan polynomial of degree `n` is `∑ i, a i * t ^ i` with independent centred normal
coefficients of variances `Var (a i) = n.choose i`. In the notation of
`TauCeti.Probability.RandomPolynomial.ZeroGram` it is the random linear combination of the
monomials `1, t, …, tⁿ` with the diagonal covariance `diagonal fun i ↦ n.choose i`.

By the binomial theorem the covariance of the values at `s` and `t` is `(1 + s t)ⁿ`. This file
computes from it the variances and the covariance of the value and the derivative at `t`, their
Gram expression `n (1 + t²)^{2(n-1)}`, and the Edelman–Kostlan zero intensity
`√n / (π (1 + t²))`. The intensity is `√n` times the standard Cauchy density, so its integral
over a set `B` is `√n` times the Cauchy measure of `B`, and over the line it is `√n`.

## Main results

* `TauCeti.zeroGram_diagonal_choose_pow`: the Gram expression is `n (1 + t²)^{2(n-1)}`.
* `TauCeti.zeroIntensity_diagonal_choose_pow`: the zero intensity is `√n / (π (1 + t²))`.
* `TauCeti.setLIntegral_zeroIntensity_diagonal_choose_pow`: its integral over any set `B` is
  `√n` times the standard Cauchy measure of `B`.
* `TauCeti.lintegral_zeroIntensity_diagonal_choose_pow`: its integral over `ℝ` is `√n`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §3.1.2.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Real

namespace TauCeti

/-! ### Binomial sums -/

private theorem sum_choose_mul_pow_mul_pow (n : ℕ) (s t : ℝ) :
    ∑ i : Fin (n + 1), s ^ (i : ℕ) * (n.choose i * t ^ (i : ℕ)) = (1 + s * t) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ s ^ i * (n.choose i * t ^ i)), add_comm 1, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_pow]
  ring

/-- The derivative in `t` of the binomial theorem for `(1 + s t)ⁿ`. -/
private theorem sum_choose_mul_pow_mul_deriv_pow (n : ℕ) (s t : ℝ) :
    ∑ i : Fin (n + 1), s ^ (i : ℕ) * (n.choose i * (i * t ^ ((i : ℕ) - 1))) =
      n * s * (1 + s * t) ^ (n - 1) := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin (n + 1)) _ ↦
    ((hasDerivAt_pow (i : ℕ) t).const_mul (n.choose i : ℝ)).const_mul (s ^ (i : ℕ))
  simp only [sum_choose_mul_pow_mul_pow] at hsum
  rw [hsum.unique ((((hasDerivAt_id' t).const_mul s).const_add 1).fun_pow n)]
  ring

/-- The mixed derivative in `s` and `t` of the binomial theorem for `(1 + s t)ⁿ`. -/
private theorem sum_choose_mul_deriv_pow_mul_deriv_pow (n : ℕ) (s t : ℝ) :
    ∑ i : Fin (n + 1), (i * s ^ ((i : ℕ) - 1)) * (n.choose i * (i * t ^ ((i : ℕ) - 1))) =
      n * (1 + s * t) ^ (n - 1) + n * (n - 1 : ℕ) * (s * t) * (1 + s * t) ^ (n - 2) := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin (n + 1)) _ ↦
    (hasDerivAt_pow (i : ℕ) s).mul_const (n.choose i * (i * t ^ ((i : ℕ) - 1)) : ℝ)
  simp only [sum_choose_mul_pow_mul_deriv_pow] at hsum
  rw [hsum.unique (((hasDerivAt_id' s).const_mul (n : ℝ)).fun_mul
    ((((hasDerivAt_id' s).mul_const t).const_add 1).fun_pow (n - 1)))]
  simp only [Nat.sub_sub]
  ring

/-! ### The value and the derivative -/

/-- **The variance of a Kostlan polynomial.** For the variances `n.choose i` the value at `t` of
`∑ i, a i * t ^ i` has variance `(1 + t²)ⁿ`. -/
@[simp]
theorem pow_dotProduct_diagonal_choose_mulVec_pow (n : ℕ) (t : ℝ) :
    (fun i : Fin (n + 1) ↦ t ^ (i : ℕ)) ⬝ᵥ
        diagonal (fun i : Fin (n + 1) ↦ (n.choose i : ℝ)) *ᵥ (fun i ↦ t ^ (i : ℕ)) =
      (1 + t ^ 2) ^ n := by
  simp only [dotProduct, mulVec_diagonal, sum_choose_mul_pow_mul_pow, sq]

/-- For the variances `n.choose i` the value and the derivative at `t` of `∑ i, a i * t ^ i` have
covariance `n t (1 + t²)ⁿ⁻¹`. -/
theorem pow_dotProduct_diagonal_choose_mulVec_deriv_pow (n : ℕ) (t : ℝ) :
    (fun i : Fin (n + 1) ↦ t ^ (i : ℕ)) ⬝ᵥ
        diagonal (fun i : Fin (n + 1) ↦ (n.choose i : ℝ)) *ᵥ
          (fun i ↦ deriv (fun x : ℝ ↦ x ^ (i : ℕ)) t) =
      n * t * (1 + t ^ 2) ^ (n - 1) := by
  simp only [dotProduct, mulVec_diagonal, deriv_pow_field, sum_choose_mul_pow_mul_deriv_pow, sq]

/-- For the variances `n.choose i` the derivative at `t` of `∑ i, a i * t ^ i` has variance
`n (1 + t²)ⁿ⁻¹ + n (n - 1) t² (1 + t²)ⁿ⁻²`. -/
theorem deriv_pow_dotProduct_diagonal_choose_mulVec_deriv_pow (n : ℕ) (t : ℝ) :
    (fun i : Fin (n + 1) ↦ deriv (fun x : ℝ ↦ x ^ (i : ℕ)) t) ⬝ᵥ
        diagonal (fun i : Fin (n + 1) ↦ (n.choose i : ℝ)) *ᵥ
          (fun i ↦ deriv (fun x : ℝ ↦ x ^ (i : ℕ)) t) =
      n * (1 + t ^ 2) ^ (n - 1) + n * (n - 1 : ℕ) * t ^ 2 * (1 + t ^ 2) ^ (n - 2) := by
  simp only [dotProduct, mulVec_diagonal, deriv_pow_field, sum_choose_mul_deriv_pow_mul_deriv_pow,
    sq]

/-- **The Gram expression of a Kostlan polynomial.** For the variances `n.choose i` the Gram
expression of the monomials `1, t, …, tⁿ` is `n (1 + t²)^{2(n-1)}`. It is positive at every `t`
when `n ≥ 1`. -/
@[simp]
theorem zeroGram_diagonal_choose_pow (n : ℕ) (t : ℝ) :
    (diagonal fun i : Fin (n + 1) ↦ (n.choose i : ℝ)).zeroGram (fun i t ↦ t ^ (i : ℕ)) t =
      n * (1 + t ^ 2) ^ (2 * (n - 1)) := by
  rw [zeroGram_def, pow_dotProduct_diagonal_choose_mulVec_pow,
    pow_dotProduct_diagonal_choose_mulVec_deriv_pow,
    deriv_pow_dotProduct_diagonal_choose_mulVec_deriv_pow]
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [Nat.add_sub_cancel, show n + 1 + 1 - 2 = n by omega]
    push_cast
    ring

/-! ### The zero intensity -/

/-- **The zero intensity of a Kostlan polynomial.** For the variances `n.choose i` the
Edelman–Kostlan zero intensity of `t ↦ ∑ i, a i * t ^ i` is `√n / (π (1 + t²))`. -/
@[simp]
theorem zeroIntensity_diagonal_choose_pow (n : ℕ) (t : ℝ) :
    (diagonal fun i : Fin (n + 1) ↦ (n.choose i : ℝ)).zeroIntensity (fun i t ↦ t ^ (i : ℕ)) t =
      √n / (π * (1 + t ^ 2)) := by
  rw [zeroIntensity_def, zeroGram_diagonal_choose_pow, pow_dotProduct_diagonal_choose_mulVec_pow,
    Real.sqrt_mul n.cast_nonneg, mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

/-- The integral of the zero intensity of a Kostlan polynomial of degree `n` over a set `B` is
`√n` times the standard Cauchy measure of `B`. -/
theorem setLIntegral_zeroIntensity_diagonal_choose_pow (n : ℕ) (B : Set ℝ) :
    ∫⁻ t in B, ENNReal.ofReal ((diagonal fun i : Fin (n + 1) ↦ (n.choose i : ℝ)).zeroIntensity
        (fun i t ↦ t ^ (i : ℕ)) t) = ENNReal.ofReal √n * cauchyMeasure 0 1 B := by
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, withDensity_apply' _ B,
    ← lintegral_const_mul _ (measurable_cauchyPDF 0 1)]
  refine lintegral_congr fun t ↦ ?_
  rw [zeroIntensity_diagonal_choose_pow, cauchyPDF_def, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  simp [cauchyPDFReal_def', div_eq_mul_inv, mul_comm]

/-- The integral of the zero intensity of a Kostlan polynomial of degree `n` over the real line
is `√n`. -/
theorem lintegral_zeroIntensity_diagonal_choose_pow (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal ((diagonal fun i : Fin (n + 1) ↦ (n.choose i : ℝ)).zeroIntensity
        (fun i t ↦ t ^ (i : ℕ)) t) = ENNReal.ofReal √n := by
  rw [← setLIntegral_univ, setLIntegral_zeroIntensity_diagonal_choose_pow, measure_univ, mul_one]

end TauCeti
