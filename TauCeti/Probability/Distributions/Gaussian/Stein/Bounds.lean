/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Bounds for the Stein solution of bounded test functions

Let `γ = gaussianReal 0 1`, `Φ = cdf γ` and `φ = gaussianPDFReal 0 1`, and let `f_h` be the
solution `TauCeti.Probability.steinSolution h` of the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ`. If `h` is integrable against `γ` and `|h - ∫ h dγ| ≤ M`
everywhere, then `f_h` is controlled by the Gaussian tail ratio:
`|f_h(w)| ≤ M (1 - Φ(|w|)) / φ(w)`. Mills' ratio bounds this ratio by `√(π/2)`, and `|w|` times it
by `1`, so `|f_h| ≤ M √(π/2)`, `|w f_h(w)| ≤ M`, and by the Stein equation in integrated form
`f_h` is `2M`-Lipschitz. For an almost everywhere strongly measurable `h` with values in `[0, 1]`
(which is then integrable) this is the bound `|f_h| ≤ √(π/2)` with the Lipschitz constant `2`.

## Main results

* `TauCeti.Probability.one_sub_cdf_abs_div_gaussianPDFReal_le`: `(1 - Φ(|w|)) / φ(w) ≤ √(π/2)`.
* `TauCeti.Probability.abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le`:
  `|w| (1 - Φ(|w|)) / φ(w) ≤ 1`.
* `TauCeti.Probability.abs_steinSolution_le_mul_one_sub_cdf_div`: if `h` is integrable against
  `γ` and `|h - ∫ h dγ| ≤ M`, then `|f_h(w)| ≤ M (1 - Φ(|w|)) / φ(w)`.
* `TauCeti.Probability.abs_steinSolution_le_of_abs_sub_le`: under the same hypotheses,
  `|f_h| ≤ M √(π/2)`, `|w f_h(w)| ≤ M`, and `f_h` is `2M`-Lipschitz.
* `TauCeti.Probability.abs_steinSolution_le_of_mem_Icc`: for an almost everywhere strongly
  measurable `h` with values in `[0, 1]`, `|f_h| ≤ √(π/2)` and `f_h` is `2`-Lipschitz.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, Theorem 3.3.1, p. 63, and its proof, p. 64.
* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer, 2011, Lemma 2.4, p. 16.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti.Probability

/-- **Mills' ratio bound at the mode.** The standard Gaussian tail ratio satisfies
`(1 - Φ(|w|)) / φ(w) ≤ √(π/2)`, with equality at `w = 0`. -/
theorem one_sub_cdf_abs_div_gaussianPDFReal_le (w : ℝ) :
    (1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w ≤ √(π / 2) := by
  have h := one_sub_cdf_gaussianReal_le_exp_div_two (abs_nonneg w)
  rw [sq_abs, neg_div] at h
  rw [div_le_iff₀ (gaussianPDFReal_pos 0 1 w one_ne_zero), gaussianPDFReal_zero_one]
  -- `√(π/2) / √(2π) = 1/2`.
  have hc : √(π / 2) * (√(2 * π))⁻¹ = 1 / 2 := by
    have hsq : π / 2 * (2 * π)⁻¹ = (1 / 2) ^ 2 := by field_simp
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), hsq]
    exact Real.sqrt_sq (by norm_num)
  calc 1 - cdf (gaussianReal 0 1) |w| ≤ exp (-(w ^ 2 / 2)) / 2 := h
    _ = √(π / 2) * ((√(2 * π))⁻¹ * exp (-(w ^ 2 / 2))) := by rw [← mul_assoc, hc]; ring

/-- **Mills' inequality.** The standard Gaussian tail ratio satisfies
`|w| (1 - Φ(|w|)) / φ(w) ≤ 1`. -/
theorem abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le (w : ℝ) :
    |w| * ((1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w) ≤ 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h := one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div (abs_pos.2 hw)
  have hφ : gaussianPDFReal 0 1 |w| = gaussianPDFReal 0 1 w := by
    rcases abs_choice w with h' | h' <;> simp [h', gaussianPDFReal_zero_neg]
  rw [hφ, lt_div_iff₀ (abs_pos.2 hw)] at h
  rw [mul_div_assoc', div_le_one (gaussianPDFReal_pos 0 1 w one_ne_zero)]
  linarith

/-- The integrand of the Stein solution of `h` with `|h - ∫ h dγ| ≤ M` is bounded on every set
`S` by `M` times the integral of `exp (-(t ^ 2 / 2))` over `S`. -/
private theorem abs_setIntegral_steinSolution_integrand_le {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t, |h t - ∫ x, h x ∂gaussianReal 0 1| ≤ M) (S : Set ℝ) :
    |∫ t in S, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2))| ≤
      M * (√(2 * π) * ∫ t in S, gaussianPDFReal 0 1 t) := by
  have hg : Integrable fun t : ℝ => M * exp (-(t ^ 2 / 2)) := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M).congr
      (ae_of_all _ fun t => ?_)
    dsimp only
    congr 2
    ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg.integrableOn (ae_of_all _ fun t => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM t) (exp_pos _).le
  · simp_rw [exp_neg_sq_div_two_eq_mul_gaussianPDFReal, integral_const_mul]

/-- **The Stein solution of a bounded test function.** If `h` is integrable against the standard
normal law `γ` and `|h - ∫ h dγ| ≤ M` everywhere, then `|f_h(w)| ≤ M (1 - Φ(|w|)) / φ(w)`. -/
theorem abs_steinSolution_le_mul_one_sub_cdf_div {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {M : ℝ}
    (hM : ∀ t, |h t - ∫ x, h x ∂gaussianReal 0 1| ≤ M) (w : ℝ) :
    |steinSolution h w| ≤
      M * ((1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w) := by
  -- The weight: `e^{w²/2} √(2π) = 1 / φ(w)`.
  have hφ : exp (w ^ 2 / 2) * √(2 * π) = (gaussianPDFReal 0 1 w)⁻¹ := by
    rw [gaussianPDFReal_zero_one, mul_inv, inv_inv, exp_neg, inv_inv, mul_comm]
  have hS : ∀ (S : Set ℝ) (I : ℝ), ∫ t in S, gaussianPDFReal 0 1 t = I →
      exp (w ^ 2 / 2) * |∫ t in S, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2))| ≤
        M * (I / gaussianPDFReal 0 1 w) := fun S I hI ↦ by
    refine (mul_le_mul_of_nonneg_left (abs_setIntegral_steinSolution_integrand_le hM S)
      (exp_pos _).le).trans_eq ?_
    rw [hI, div_eq_mul_inv I, ← hφ]
    ring
  rcases le_total w 0 with hw | hw
  · -- For `w ≤ 0` use the integral over `(-∞, w]`, of `φ`-mass `Φ(w) = 1 - Φ(|w|)`.
    rw [steinSolution_def, abs_mul, abs_of_pos (exp_pos _)]
    refine hS _ _ ?_
    rw [← measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero, ← cdf_eq_real,
      abs_of_nonpos hw, cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
  · -- For `w ≥ 0` use the integral over `(w, ∞)`, of `φ`-mass `1 - Φ(w)`.
    rw [steinSolution_eq_neg_integral_Ioi hh, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
    refine hS _ _ ?_
    rw [integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero, abs_of_nonneg hw]
    simp [cdf_gaussianReal_zero_one_neg]

/-- **Bounds for the Stein solution of a bounded test function.** If `h` is integrable against the
standard normal law `γ` and `|h - ∫ h dγ| ≤ M` everywhere, then `|f_h| ≤ M √(π/2)`,
`|w f_h(w)| ≤ M` for every `w`, and `f_h` is `2M`-Lipschitz. -/
theorem abs_steinSolution_le_of_abs_sub_le {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    {M : ℝ≥0} (hM : ∀ t, |h t - ∫ x, h x ∂gaussianReal 0 1| ≤ M) :
    (∀ w, |steinSolution h w| ≤ M * √(π / 2)) ∧ (∀ w, |w * steinSolution h w| ≤ M) ∧
      LipschitzWith (2 * M) (steinSolution h) := by
  have hf := abs_steinSolution_le_mul_one_sub_cdf_div hh hM
  have hwf : ∀ w, |w * steinSolution h w| ≤ M := fun w ↦ by
    rw [abs_mul]
    calc |w| * |steinSolution h w|
        ≤ |w| * (M * ((1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w)) :=
          mul_le_mul_of_nonneg_left (hf w) (abs_nonneg w)
      _ = M * (|w| * ((1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w)) := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
          (abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le w) M.coe_nonneg
      _ = M := mul_one _
  refine ⟨fun w ↦ (hf w).trans (mul_le_mul_of_nonneg_left
    (one_sub_cdf_abs_div_gaussianPDFReal_le w) M.coe_nonneg), hwf, ?_⟩
  -- The version `w f_h(w) + h(w) - ∫ h dγ` of `f_h′` is bounded by `2M`.
  refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, steinSolution_sub_eq_integral hh x y, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M) fun w _ ↦ ?_).trans_eq
    ?_
  · rw [Real.norm_eq_abs, add_sub_assoc]
    refine (abs_add_le _ _).trans ?_
    linarith [hwf w, hM w]
  · rw [abs_sub_comm]
    push_cast
    ring

/-- **Indicator-type test functions.** For an `h` with values in `[0, 1]` that is almost everywhere
strongly measurable for the standard normal law (for instance a measurable `h`), the Stein
solution satisfies `|f_h| ≤ √(π/2)` and is `2`-Lipschitz. -/
theorem abs_steinSolution_le_of_mem_Icc {h : ℝ → ℝ} (hm : AEStronglyMeasurable h (gaussianReal 0 1))
    (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    (∀ x, |steinSolution h x| ≤ √(π / 2)) ∧ LipschitzWith 2 (steinSolution h) := by
  have hint : Integrable h (gaussianReal 0 1) :=
    Integrable.of_bound hm 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh x).1]
      exact (hh x).2)
  -- `h` and its mean both lie in `[0, 1]`.
  have hc : ∫ x, h x ∂gaussianReal 0 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun x ↦ (hh x).1, (integral_mono hint (integrable_const 1)
      fun x ↦ (hh x).2).trans_eq (by simp)⟩
  have hM : ∀ t, |h t - ∫ x, h x ∂gaussianReal 0 1| ≤ ((1 : ℝ≥0) : ℝ) := fun t ↦ by
    rw [NNReal.coe_one, abs_sub_le_iff]
    constructor <;> linarith [(hh t).1, (hh t).2, hc.1, hc.2]
  obtain ⟨hb, -, hL⟩ := abs_steinSolution_le_of_abs_sub_le hint hM
  exact ⟨fun x ↦ (hb x).trans_eq (by simp), by simpa using hL⟩

end TauCeti.Probability
