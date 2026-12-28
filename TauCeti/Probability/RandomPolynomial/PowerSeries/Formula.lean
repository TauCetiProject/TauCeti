/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Probability.RandomPolynomial.PowerSeries
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Series
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel

/-!
# The mean number of real zeros of a Gaussian random power series

Let `F(t) = ∑ k, a k t ^ k` with independent centred Gaussian coefficients `a k` of variances `c k`,
where `∑ k, c k r ^ (2 k) < ∞` for every `r < R` and `c 0 ≠ 0`. This file proves that the mean
number of zeros of `F` in a Borel subset `B` of `{t | |t| < R}` is the integral over `B` of the
Edelman–Kostlan intensity

`π⁻¹ (Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / Var F(t)`,

and evaluates it for the variances `c k = 1 / k!`. Then the series is a random entire function, and
its zeros are spread over the line with the constant intensity `1 / π`.

The constant coefficient `a 0` is independent of the rest `G = F - a 0` of the series, and the zeros
of `F` are the points where `G` attains the random level `-a 0`. So the mean count is given by the
Kac–Rice formula at an independent random level,
`TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`. The hypothesis `c 0 ≠ 0` cannot be
dropped: if `a 0 = 0` almost surely, then `t = 0` is almost surely a zero.

## Main results

* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries`: the general formula.
* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries_of_variance_inv_factorial`:
  variances `1 / k!`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §§3.2 and 3.2.3.
-/

public section

open Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}
  {R : ℝ≥0∞}

/-- **The mean number of zeros of a Gaussian random power series.** Let `a k` be independent with
laws `N(0, c k)`, where `c 0 ≠ 0`, let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every
`r < R`, and let `F(x) = ∑' k, a k x ^ k`. Then the mean number of zeros of `F` in a Borel set `B`
of points `t` with `|t| < R` is the integral over `B` of the Edelman–Kostlan intensity
`(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))`. Both sides may be infinite. -/
theorem lintegral_encard_zeros_randomPowerSeries
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P) (hc0 : c 0 ≠ 0)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {B : Set ℝ} (hB : MeasurableSet B) (hBR : ∀ t ∈ B, ENNReal.ofReal |t| < R) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
              cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
                fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
            cov[fun ω ↦ ∑' k, a k ω * t ^ k,
              fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2) /
          (π * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P])) := by
  have hA : IsGaussianProcess a P :=
    hind.isGaussianProcess_of_hasGaussianLaw fun k ↦ (ha k).hasGaussianLaw
  have hG : IsGaussianProcess (fun k ↦ a (k + 1)) P := hA.comp_right Nat.succ
  have hmean (k : ℕ) : P[a (k + 1)] = 0 := (ha (k + 1)).integral_gaussianReal
  have hL (k : ℕ) : MemLp (a k) 2 P := (ha k).hasGaussianLaw.memLp_two
  have hc' (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) :
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k) :=
    (summable_integral_sq_mul_iff_of_hasLaw_gaussianReal ha _).2 (hc r hr)
  have hi : IndepFun (fun ω k ↦ a (k + 1) ω) (a 0) P :=
    (hind.indepFun_compl_singleton (fun k ↦ (ha k).aemeasurable) 0).comp
      (φ := fun (x : {j : ℕ // j ≠ 0} → ℝ) (k : ℕ) ↦ x ⟨k + 1, k.succ_ne_zero⟩)
      (by fun_prop) measurable_id
  -- The zeros of the series are the points where the rest of it attains the level `-a 0`.
  have hset : ∀ᵐ ω ∂P, ({t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard : ℝ≥0∞) =
      {t ∈ B | a 0 ω + ∑' k, a (k + 1) ω * t ^ (k + 1) = 0}.encard := by
    filter_upwards [ae_tsum_mul_pow_eq_add_tsum_succ (fun k ↦ hL (k + 1)) hc'] with ω hω
    congr 2
    ext t
    exact and_congr_right fun ht ↦ by rw [hω t (hBR t ht)]
  rw [lintegral_congr_ae hset,
    lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal (X := fun ω k ↦ a (k + 1) ω)
      (G := fun t x ↦ ∑' k, x k * t ^ (k + 1)) hc0 (ha 0)
      (.of_eval fun k ↦ (ha (k + 1)).aemeasurable) hi (by fun_prop) hB
      ((ae_map_analyticOnNhd_tsum_mul_pow_succ (fun k ↦ hL (k + 1)) hc').mono
        fun x hx t ht ↦ (hx t (hBR t ht)).differentiableAt)
      (ae_restrict_of_forall_mem hB fun t ht ↦
        hG.hasGaussianLaw_tsum_mul_pow_succ_deriv hc' (hBR t ht))
      (ae_restrict_of_forall_mem hB fun t ht ↦
        hG.integral_tsum_mul_pow_succ hmean hc' (hBR t ht))
      (ae_restrict_of_forall_mem hB fun t ht ↦
        hG.integral_deriv_tsum_mul_pow_succ hmean hc' (hBR t ht))]
  refine setLIntegral_congr_fun hB fun t ht ↦ ?_
  have hF := hA.iteratedDeriv_tsum_mul_pow hc'
  have hF0 := (hF.hasGaussianLaw_eval (0, ⟨t, hBR t ht⟩)).aemeasurable
  have hF1 := (hF.hasGaussianLaw_eval (1, ⟨t, hBR t ht⟩)).aemeasurable
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hF0 hF1
  dsimp only
  rw [covariance_self hF0, covariance_self hF1,
    ← hG.add_variance_tsum_mul_pow_succ (hL 0) hi.symm hc' (hBR t ht), (ha 0).variance_gaussianReal,
    hG.covariance_tsum_mul_pow_succ_deriv (hL 0) hi.symm hc' (hBR t ht),
    variance_congr ((ae_deriv_tsum_mul_pow_succ_eq (fun k ↦ hL (k + 1)) hc').mono
      fun ω hω ↦ hω t (hBR t ht))]

open scoped Nat in
/-- **The zeros of the random entire series with variances `1 / k!`.** Let `a k` be independent
centred normal variables of variances `1 / k!`. Then the mean number of zeros of `∑' k, a k t ^ k`
in a Borel set `B ⊆ ℝ` is `volume B / π`. -/
theorem lintegral_encard_zeros_randomPowerSeries_of_variance_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      volume B * ENNReal.ofReal (1 / π) := by
  have hc (r : ℝ≥0) (_ : (r : ℝ≥0∞) < ⊤) :
      Summable fun k ↦ (((k ! : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) := by
    simpa [pow_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial ((r : ℝ) ^ 2)
  rw [lintegral_encard_zeros_randomPowerSeries ha hind (by simp) hc hB fun _ _ ↦
    ENNReal.ofReal_lt_top]
  simp only [zeroIntensity_randomPowerSeries_of_variance_inv_factorial ha hind]
  rw [setLIntegral_const, mul_comm]

end TauCeti.Probability
