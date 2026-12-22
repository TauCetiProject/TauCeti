/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.LoopEquation
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.TemperateGrowth
import TauCeti.Probability.Distributions.Semicircle.Chebyshev
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Basic
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Fluctuation
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Mean
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Linearization of the loop equations of the Gaussian ensembles

Let `H` be the matrix of the Gaussian ensemble of dimension `N` and let `φ` be functions of its
coordinates that are bounded by `1` uniformly in `N`. This file finds the limit behaviour, as
`N → ∞`, of the covariance of `φ` with linear statistics of `H`. The law of large numbers holds for
measurable `φ`; the loop equations need `φ` of temperate growth, because they differentiate it.

In the loop equation for `E[φ tr (H Sₖ₊₁(H))]` the products `tr Sᵢ(H) tr Sⱼ(H)`, over `i + j = k`,
are expanded about the means. The products of the centred traces have bounded expectation, by the
variance bound for linear statistics, and carry a factor `N⁻¹`. In the terms that are linear in a
centred trace, the coefficients are the normalized means `N⁻¹ E tr Sᵢ(H)`, which tend to
`∫ Sᵢ dσ`, where `σ` is the standard semicircle law. This is `1` for `i = 0` and `0` for `i ≠ 0`, so
only the two terms with `tr Sₖ(H)` survive. Since `X Sₖ₊₁ - 2 Sₖ = Cₖ₊₂`, what is left is the
covariance of `φ` with `tr Cₖ₊₂(H)`, where `Cₖ(2 cos θ) = 2 cos kθ`, expressed through the
derivatives of `φ` alone. No bound on the operator norm of `H` and no rate for the convergence of
the means is needed.

## Main results

* `TauCeti.Probability.tendsto_integral_mul_trace_aeval_chebyshevC_sub`: the covariance of `φ` with
  `tr Cₖ₊₁(H)` is `E[∑ ∂φ tr (E ab Sₖ(H))]` up to an error tending to `0`.
* `TauCeti.Probability.tendsto_integral_mul_inv_mul_trace_aeval_sub`: `E[φ N⁻¹ tr p(H)]` is
  `(∫ p dσ) E[φ]` up to an error tending to `0`.

## References

* K. Johansson, *On fluctuations of eigenvalues of random Hermitian matrices*, Duke Mathematical
  Journal 91 (1998), 151–204.
* G. Lambert, M. Ledoux, C. Webb, *Quantitative normal approximation of linear statistics of
  β-ensembles*, Annals of Probability 47 (2019), 2619–2685.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Polynomial ProbabilityTheory
open Polynomial.Chebyshev (C S)
open scoped Topology

namespace TauCeti.Probability

section Fluct

variable {ι : Type*} [Fintype ι] {φ F G : (ι → ℝ) → ℂ}

local notation "γ" => Measure.pi fun _ : ι ↦ gaussianReal 0 1

/-- The covariance `E[φ F] - E[φ] E[F]`, bilinear in the complex variables `φ` and `F`, under
independent standard Gaussian coordinates. -/
private def fluct (φ F : (ι → ℝ) → ℂ) : ℂ :=
  ∫ g, φ g * F g ∂γ - (∫ g, φ g ∂γ) * ∫ g, F g ∂γ

private theorem integrable_mul (hφ : MemLp φ 2 γ) (hF : F.HasTemperateGrowth) :
    Integrable (fun g ↦ φ g * F g) γ :=
  hφ.integrable_mul (hF.memLp_of_isGaussian _ (p := 2) ENNReal.ofNat_ne_top)

private theorem fluct_add (hφ : MemLp φ 2 γ) (hF : F.HasTemperateGrowth)
    (hG : G.HasTemperateGrowth) :
    fluct φ (fun g ↦ F g + G g) = fluct φ F + fluct φ G := by
  simp only [fluct, mul_add]
  rw [integral_add (integrable_mul hφ hF) (integrable_mul hφ hG),
    integral_add (hF.integrable_of_isGaussian _) (hG.integrable_of_isGaussian _)]
  ring

private theorem fluct_const_mul (c : ℂ) (φ F : (ι → ℝ) → ℂ) :
    fluct φ (fun g ↦ c * F g) = c * fluct φ F := by
  simp only [fluct, mul_left_comm _ c, integral_const_mul]
  ring

private theorem fluct_const (φ : (ι → ℝ) → ℂ) (c : ℂ) : fluct φ (fun _ ↦ c) = 0 := by
  simp [fluct, integral_mul_const]

private theorem fluct_sum {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℂ}
    (hφ : MemLp φ 2 γ) (hF : ∀ k ∈ s, (F k).HasTemperateGrowth) :
    fluct φ (fun g ↦ ∑ k ∈ s, F k g) = ∑ k ∈ s, fluct φ (F k) := by
  simp only [fluct, Finset.mul_sum]
  rw [integral_finsetSum _ fun k hk ↦ integrable_mul hφ (hF k hk),
    integral_finsetSum _ fun k hk ↦ (hF k hk).integrable_of_isGaussian _, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

private theorem norm_fluct_le (hφ1 : ∀ g, ‖φ g‖ ≤ 1) (hF : F.HasTemperateGrowth) :
    ‖fluct φ F‖ ≤ 2 * ∫ g, ‖F g‖ ∂γ := by
  have hint := (hF.integrable_of_isGaussian γ).norm
  have h₁ : ‖∫ g, φ g * F g ∂γ‖ ≤ ∫ g, ‖F g‖ ∂γ :=
    norm_integral_le_of_norm_le hint (.of_forall fun g ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 g))
  have h₂ : ‖∫ g, φ g ∂γ‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := γ) (.of_forall hφ1)
  calc ‖fluct φ F‖ ≤ ‖∫ g, φ g * F g ∂γ‖ + ‖∫ g, φ g ∂γ‖ * ‖∫ g, F g ∂γ‖ := by
        rw [← norm_mul]
        exact norm_sub_le _ _
    _ ≤ ∫ g, ‖F g‖ ∂γ + 1 * ∫ g, ‖F g‖ ∂γ :=
        add_le_add h₁ (mul_le_mul h₂ (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one)
    _ = 2 * ∫ g, ‖F g‖ ∂γ := by ring

/-- Expanding a product about the means: `E[F] = a` and `E[G] = b` give
`cov(φ, F G) = cov(φ, (F - a)(G - b)) + a cov(φ, G) + b cov(φ, F)`; the identity holds for all `a`
and `b`. -/
private theorem fluct_mul (hφ : MemLp φ 2 γ) (hF : F.HasTemperateGrowth)
    (hG : G.HasTemperateGrowth) (a b : ℂ) :
    fluct φ (fun g ↦ F g * G g) =
      fluct φ (fun g ↦ (F g - a) * (G g - b)) + a * fluct φ G + b * fluct φ F := by
  have hc (c : ℂ) : (fun _ : ι → ℝ ↦ c).HasTemperateGrowth := .const c
  have h (g : ι → ℝ) : F g * G g = (F g - a) * (G g - b) + (a * G g + (b * F g + -(a * b))) := by
    ring
  simp only [h]
  rw [fluct_add hφ ((hF.fun_sub (hc a)).fun_mul (hG.fun_sub (hc b)))
    (((hc a).fun_mul hG).fun_add (((hc b).fun_mul hF).fun_add (hc _))),
    fluct_add hφ ((hc a).fun_mul hG) (((hc b).fun_mul hF).fun_add (hc _)),
    fluct_add hφ ((hc b).fun_mul hF) (hc _), fluct_const, fluct_const_mul, fluct_const_mul]
  ring

end Fluct

section LinearStatistic

variable {β n : ℕ}

/-- The linear statistic `tr p(H)`. -/
private def linStat (β n : ℕ) (p : ℝ[X]) (g : Fin n × Fin n → ℝ) : ℂ :=
  (aeval (gaussianEnsemble β n g) p).trace

/-- The mean of the linear statistic `tr p(H)`. -/
private def linMean (β n : ℕ) (p : ℝ[X]) : ℂ :=
  ∫ g, linStat β n p g ∂(Measure.pi fun _ ↦ gaussianReal 0 1)

/-- The term of the loop equation in which the test function `φ` is differentiated. -/
private def loopDeriv (β n : ℕ) (φ : (Fin n × Fin n → ℝ) → ℂ) (p : ℝ[X]) : ℂ :=
  ∫ g, ∑ ab, fderiv ℝ φ g (Pi.single ab 1) *
    (gaussianEnsemble β n (Pi.single ab 1) * aeval (gaussianEnsemble β n g) p).trace
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)

private theorem hasTemperateGrowth_linStat (p : ℝ[X]) : (linStat β n p).HasTemperateGrowth :=
  hasTemperateGrowth_trace_aeval_gaussianEnsemble p

/-- The loop equation as an identity for covariances: the constant test function has no derivative
term, so subtracting its loop equation centres the statistics. -/
private theorem fluct_linStat_X_mul {φ : (Fin n × Fin n → ℝ) → ℂ} (hφ : φ.HasTemperateGrowth)
    (k : ℕ) :
    fluct φ (linStat β n (X * S ℝ (k + 1 : ℕ))) = (n : ℂ)⁻¹ * ∑ p ∈ antidiagonal k,
        (fluct φ (fun g ↦ linStat β n (S ℝ p.1) g * linStat β n (S ℝ p.2) g) +
          if β = 1 then fluct φ (linStat β n (S ℝ p.1 * S ℝ p.2)) else 0) +
      loopDeriv β n φ (S ℝ (k + 1 : ℕ)) := by
  set Q : (Fin n × Fin n → ℝ) → ℂ := fun g ↦ (n : ℂ)⁻¹ * ∑ p ∈ antidiagonal k,
    (linStat β n (S ℝ p.1) g * linStat β n (S ℝ p.2) g +
      if β = 1 then linStat β n (S ℝ p.1 * S ℝ p.2) g else 0) with hQ
  have hφQ := integral_mul_trace_aeval_X_mul_chebyshevS_succ (β := β) hφ k
  have h1Q := integral_mul_trace_aeval_X_mul_chebyshevS_succ (β := β) (n := n)
    (φ := fun _ ↦ 1) (.const 1) k
  have hz (g v : Fin n × Fin n → ℝ) : fderiv ℝ (fun _ : Fin n × Fin n → ℝ ↦ (1 : ℂ)) g v = 0 := by
    simp
  simp only [one_mul, hz, zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at h1Q
  have hfl : fluct φ (linStat β n (X * S ℝ (k + 1 : ℕ))) =
      fluct φ Q + loopDeriv β n φ (S ℝ (k + 1 : ℕ)) := by
    simp only [fluct, linStat, loopDeriv, hQ]
    rw [hφQ, h1Q]
    ring
  have hterm (p : ℕ × ℕ) : (fun g ↦ linStat β n (S ℝ p.1) g * linStat β n (S ℝ p.2) g +
      if β = 1 then linStat β n (S ℝ p.1 * S ℝ p.2) g else 0).HasTemperateGrowth := by
    refine ((hasTemperateGrowth_linStat _).fun_mul (hasTemperateGrowth_linStat _)).fun_add ?_
    split_ifs
    exacts [hasTemperateGrowth_linStat _, .const 0]
  have hφ2 := hφ.memLp_of_isGaussian (Measure.pi fun _ ↦ gaussianReal 0 1) (p := 2)
    ENNReal.ofNat_ne_top
  rw [hfl, hQ, fluct_const_mul, fluct_sum _ hφ2 fun p _ ↦ hterm p]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs
  · exact fluct_add hφ2 ((hasTemperateGrowth_linStat _).fun_mul (hasTemperateGrowth_linStat _))
      (hasTemperateGrowth_linStat _)
  · simp only [add_zero]

/-- The loop equation for the covariance of `φ` with `tr Cₖ₊₂(H)`. Up to the derivative term it is
a sum of products in which one factor is small when `n` is large: the normalized means are close to
those of the semicircle law, which are `1` for `S₀` and `0` for the other `Sᵢ`. -/
private theorem fluct_linStat_chebyshevC_add_two {φ : (Fin n × Fin n → ℝ) → ℂ}
    (hφ : φ.HasTemperateGrowth) (k : ℕ) :
    fluct φ (linStat β n (C ℝ (k + 2 : ℕ))) - loopDeriv β n φ (S ℝ (k + 1 : ℕ)) =
      ∑ p ∈ antidiagonal k,
        (((n : ℂ)⁻¹ * linMean β n (S ℝ p.1) - if p.1 = 0 then 1 else 0) *
            fluct φ (linStat β n (S ℝ p.2)) +
          ((n : ℂ)⁻¹ * linMean β n (S ℝ p.2) - if p.2 = 0 then 1 else 0) *
            fluct φ (linStat β n (S ℝ p.1)) +
          (n : ℂ)⁻¹ * (fluct φ (fun g ↦ (linStat β n (S ℝ p.1) g - linMean β n (S ℝ p.1)) *
              (linStat β n (S ℝ p.2) g - linMean β n (S ℝ p.2))) +
            if β = 1 then fluct φ (linStat β n (S ℝ p.1 * S ℝ p.2)) else 0)) := by
  have hT (q : ℝ[X]) := hasTemperateGrowth_linStat (β := β) (n := n) q
  have hC : C ℝ (k + 2 : ℕ) = X * S ℝ (k + 1 : ℕ) - (S ℝ k + S ℝ k) := by
    rw [Polynomial.Chebyshev.C_eq_S_sub_S]
    push_cast
    rw [Polynomial.Chebyshev.S_add_two, add_sub_cancel_right]
    ring
  have hlin : linStat β n (C ℝ (k + 2 : ℕ)) = fun g ↦
      linStat β n (X * S ℝ (k + 1 : ℕ)) g + -2 * linStat β n (S ℝ k) g := by
    ext g
    simp only [linStat, hC, map_sub, map_add, trace_sub, trace_add]
    ring
  have hδ : ∑ p ∈ antidiagonal k, ((if p.1 = 0 then 1 else 0) * fluct φ (linStat β n (S ℝ p.2)) +
      (if p.2 = 0 then 1 else 0) * fluct φ (linStat β n (S ℝ p.1))) =
        2 * fluct φ (linStat β n (S ℝ k)) := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    · rw [Finset.sum_eq_single (0, k)] <;> aesop
    · rw [Finset.sum_eq_single (k, 0)] <;> aesop
  have hφ2 := hφ.memLp_of_isGaussian (Measure.pi fun _ ↦ gaussianReal 0 1) (p := 2)
    ENNReal.ofNat_ne_top
  -- Expanding the products about the means splits the right-hand side into the terms of the loop
  -- equation and the terms with a Kronecker delta.
  trans (n : ℂ)⁻¹ * ∑ p ∈ antidiagonal k,
      (fluct φ (fun g ↦ linStat β n (S ℝ p.1) g * linStat β n (S ℝ p.2) g) +
        if β = 1 then fluct φ (linStat β n (S ℝ p.1 * S ℝ p.2)) else 0) -
      ∑ p ∈ antidiagonal k, ((if p.1 = 0 then 1 else 0) * fluct φ (linStat β n (S ℝ p.2)) +
        (if p.2 = 0 then 1 else 0) * fluct φ (linStat β n (S ℝ p.1)))
  · rw [hlin, fluct_add hφ2 (hT _) ((Function.HasTemperateGrowth.const _).fun_mul (hT _)),
      fluct_const_mul, fluct_linStat_X_mul hφ, hδ]
    ring
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fluct_mul hφ2 (hT _) (hT _) (linMean β n (S ℝ p.1)) (linMean β n (S ℝ p.2))]
    ring

private theorem linStat_eq_ofReal (p : ℝ[X]) (g : Fin n × Fin n → ℝ) :
    linStat β n p g = ((aeval (gaussianEnsemble β n g) p).trace.re : ℂ) :=
  (ofReal_re_trace_aeval_gaussianEnsemble g p).symm

private theorem linMean_eq_ofReal (p : ℝ[X]) :
    linMean β n p = ((∫ g, (aeval (gaussianEnsemble β n g) p).trace.re
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) : ℝ) : ℂ) := by
  simp only [linMean, linStat_eq_ofReal]
  exact integral_complex_ofReal

/-- The linear statistic and its mean are real, so the second moment of the centred statistic is
its variance, which is bounded uniformly in the dimension. -/
private theorem exists_forall_integral_norm_linStat_sub_sq_le (β : ℕ) (p : ℝ[X]) :
    ∃ B, ∀ n : ℕ, ∫ g, ‖linStat β (n + 1) p g - linMean β (n + 1) p‖ ^ 2
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤ B := by
  obtain ⟨B, hB⟩ := exists_forall_variance_re_trace_aeval_gaussianEnsemble_le β p
  refine ⟨B, fun n ↦ (le_of_eq ?_).trans (hB n)⟩
  have hF := hasTemperateGrowth_re_trace_aeval_gaussianEnsemble (β := β) (n := n + 1) p
  rw [variance_eq_integral hF.1.continuous.aemeasurable]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [linStat_eq_ofReal, linMean_eq_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

variable {φ : ∀ n : ℕ, (Fin (n + 1) × Fin (n + 1) → ℝ) → ℂ}

private theorem exists_forall_norm_fluct_linStat_le
    (hφ : ∀ n, AEStronglyMeasurable (φ n) (Measure.pi fun _ ↦ gaussianReal 0 1))
    (hφ1 : ∀ n g, ‖φ n g‖ ≤ 1) (β : ℕ) (p : ℝ[X]) :
    ∃ B, ∀ n : ℕ, ‖fluct (φ n) (linStat β (n + 1) p)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_forall_integral_abs_re_trace_aeval_gaussianEnsemble_sub_le β p
  refine ⟨2 * B, fun n ↦ ?_⟩
  set m := linMean β (n + 1) p
  have hT := hasTemperateGrowth_linStat (β := β) (n := n + 1) p
  have hc : (fun g ↦ linStat β (n + 1) p g - m).HasTemperateGrowth := hT.fun_sub (.const m)
  have hsub : fluct (φ n) (linStat β (n + 1) p) =
      fluct (φ n) (fun g ↦ linStat β (n + 1) p g - m) := by
    simp only [sub_eq_add_neg]
    rw [fluct_add (.of_bound (hφ n) 1 (.of_forall (hφ1 n))) hT (.const _), fluct_const, add_zero]
  rw [hsub]
  refine (norm_fluct_le (hφ1 n) hc).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  simpa only [m, linStat_eq_ofReal, linMean_eq_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] using hB n

private theorem exists_forall_norm_fluct_mul_le (hφ1 : ∀ n g, ‖φ n g‖ ≤ 1) (β : ℕ) (p q : ℝ[X]) :
    ∃ B, ∀ n : ℕ, ‖fluct (φ n) (fun g ↦ (linStat β (n + 1) p g - linMean β (n + 1) p) *
      (linStat β (n + 1) q g - linMean β (n + 1) q))‖ ≤ B := by
  obtain ⟨A, hA⟩ := exists_forall_integral_norm_linStat_sub_sq_le β p
  obtain ⟨B, hB⟩ := exists_forall_integral_norm_linStat_sub_sq_le β q
  refine ⟨A + B, fun n ↦ ?_⟩
  have hc (r : ℝ[X]) :
      (fun g ↦ linStat β (n + 1) r g - linMean β (n + 1) r).HasTemperateGrowth :=
    (hasTemperateGrowth_linStat r).fun_sub (.const _)
  have hsq (r : ℝ[X]) : Integrable (fun g ↦ ‖linStat β (n + 1) r g - linMean β (n + 1) r‖ ^ 2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ((hc r).memLp_of_isGaussian _ (p := 2) (by simp)).integrable_norm_pow two_ne_zero
  refine (norm_fluct_le (hφ1 n) ((hc p).fun_mul (hc q))).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono (((hc p).fun_mul (hc q)).integrable_of_isGaussian _ |>.norm.const_mul 2)
    ((hsq p).add (hsq q)) fun g ↦ ?_).trans ?_
  · simp only [norm_mul, Pi.add_apply]
    nlinarith [sq_nonneg (‖linStat β (n + 1) p g - linMean β (n + 1) p‖ -
      ‖linStat β (n + 1) q g - linMean β (n + 1) q‖)]
  · rw [integral_add' (hsq p) (hsq q)]
    exact add_le_add (hA n) (hB n)

private theorem tendsto_inv_mul_linMean_sub (β : ℕ) (p : ℝ[X]) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * linMean β (n + 1) p -
      (∫ x, p.eval x ∂semicircleReal 0 1 : ℝ)) atTop (𝓝 0) := by
  have h := ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_inv_mul_integral_re_trace_aeval_gaussianEnsemble β p)).sub_const
      ((∫ x, p.eval x ∂semicircleReal 0 1 : ℝ) : ℂ)
  rw [sub_self] at h
  exact h.congr fun n ↦ by simp [linMean_eq_ofReal]

private theorem tendsto_inv_mul_linMean_chebyshevS (β k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * linMean β (n + 1) (S ℝ k) - if k = 0 then 1 else 0)
      atTop (𝓝 0) := by
  have h := tendsto_inv_mul_linMean_sub β (S ℝ k)
  rw [integral_eval_S_semicircleReal] at h
  exact h.congr fun n ↦ by split_ifs <;> simp

/-- **The law of large numbers for linear statistics, against bounded test functions.** Let `H` be
the matrix of the Gaussian ensemble of dimension `N = n + 1`, let `φ n` be measurable functions of
its coordinates with `|φ n| ≤ 1`, and let `σ` be the standard semicircle law. Then
`E[φ N⁻¹ tr p(H)]` agrees with `(∫ p dσ) E[φ]` up to an error tending to `0`. -/
theorem tendsto_integral_mul_inv_mul_trace_aeval_sub (β : ℕ) (p : ℝ[X])
    (hφ : ∀ n, AEStronglyMeasurable (φ n) (Measure.pi fun _ ↦ gaussianReal 0 1))
    (hφ1 : ∀ n g, ‖φ n g‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦
      ∫ g, φ n g * (((n + 1 : ℕ) : ℂ)⁻¹ * (aeval (gaussianEnsemble β (n + 1) g) p).trace)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) -
        (∫ x, p.eval x ∂semicircleReal 0 1 : ℝ) *
          ∫ g, φ n g ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hφ2 : ∀ n : ℕ, ‖∫ g, φ n g ∂(Measure.pi fun _ ↦ gaussianReal 0 1)‖ ≤ 1 := fun n ↦ by
    simpa using norm_integral_le_of_norm_le_const
      (μ := Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1) (.of_forall (hφ1 n))
  have h := (hN.zero_mul_isBoundedUnder_le (isBoundedUnder_of (f := atTop) (r := (· ≤ ·))
    (exists_forall_norm_fluct_linStat_le hφ hφ1 β p))).add
      ((tendsto_inv_mul_linMean_sub β p).zero_mul_isBoundedUnder_le
        (isBoundedUnder_of (f := atTop) (r := (· ≤ ·)) ⟨1, hφ2⟩))
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [fluct, linStat, linMean, mul_left_comm (φ n _), integral_const_mul]
  ring

/-- **The linearized loop equations.** Let `H` be the matrix of the Gaussian ensemble of dimension
`N = n + 1` and let `φ n` be functions of temperate growth of its coordinates with `|φ n| ≤ 1`.
Then the covariance `E[φ (tr Cₖ₊₁(H) - E tr Cₖ₊₁(H))]` agrees up to an error tending to `0` with
`E[∑ ∂φ tr (E ab Sₖ(H))]`, the sum over the coordinates `ab` of the derivatives of `φ` in the
direction `ab`, where `E ab = gaussianEnsemble β N (Pi.single ab 1)`. -/
theorem tendsto_integral_mul_trace_aeval_chebyshevC_sub (β k : ℕ)
    (hφ : ∀ n, (φ n).HasTemperateGrowth) (hφ1 : ∀ n g, ‖φ n g‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦
      ∫ g, φ n g * ((aeval (gaussianEnsemble β (n + 1) g) (C ℝ (k + 1 : ℕ))).trace -
          ∫ g', (aeval (gaussianEnsemble β (n + 1) g') (C ℝ (k + 1 : ℕ))).trace
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) -
        ∫ g, ∑ ab, fderiv ℝ (φ n) g (Pi.single ab 1) *
          (gaussianEnsemble β (n + 1) (Pi.single ab 1) *
            aeval (gaussianEnsemble β (n + 1) g) (S ℝ k)).trace
              ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  have hcov (n : ℕ) (p : ℝ[X]) : ∫ g, φ n g * ((aeval (gaussianEnsemble β (n + 1) g) p).trace -
      ∫ g', (aeval (gaussianEnsemble β (n + 1) g') p).trace
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      fluct (φ n) (linStat β (n + 1) p) := by
    simp only [mul_sub, fluct, linStat]
    rw [integral_sub (((hφ n).fun_mul
      (hasTemperateGrowth_trace_aeval_gaussianEnsemble p)).integrable_of_isGaussian _)
      (((hφ n).integrable_of_isGaussian _).mul_const _), integral_mul_const]
  simp only [hcov]
  rcases k with _ | k
  · -- The first loop equation is exact.
    refine tendsto_const_nhds.congr fun n ↦ (sub_eq_zero.2 ?_).symm
    have h := integral_mul_trace_gaussianEnsemble (β := β) (hφ n)
    have h1 := integral_mul_trace_gaussianEnsemble (β := β) (n := n + 1) (φ := fun _ ↦ 1) (.const 1)
    have hz (g v : Fin (n + 1) × Fin (n + 1) → ℝ) :
        fderiv ℝ (fun _ : Fin (n + 1) × Fin (n + 1) → ℝ ↦ (1 : ℂ)) g v = 0 := by simp
    simp only [one_mul, hz, zero_mul, Finset.sum_const_zero, integral_zero] at h1
    simpa [fluct, linStat, h1] using h
  · have hN : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hbdd (p : ℝ[X]) := isBoundedUnder_of (f := atTop) (r := (· ≤ ·))
      (exists_forall_norm_fluct_linStat_le (fun n ↦ (hφ n).1.continuous.aestronglyMeasurable)
        hφ1 β p)
    have hbdd₂ (p q : ℝ[X]) := isBoundedUnder_of (f := atTop) (r := (· ≤ ·))
      (exists_forall_norm_fluct_mul_le hφ1 β p q)
    have h₁ (p : ℕ × ℕ) := (tendsto_inv_mul_linMean_chebyshevS β p.1).zero_mul_isBoundedUnder_le
      (hbdd (S ℝ p.2))
    have h₂ (p : ℕ × ℕ) := (tendsto_inv_mul_linMean_chebyshevS β p.2).zero_mul_isBoundedUnder_le
      (hbdd (S ℝ p.1))
    have h₃ (p : ℕ × ℕ) := hN.zero_mul_isBoundedUnder_le (hbdd₂ (S ℝ p.1) (S ℝ p.2))
    have h₄ (p : ℕ × ℕ) : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
        if β = 1 then fluct (φ n) (linStat β (n + 1) (S ℝ p.1 * S ℝ p.2)) else 0) atTop (𝓝 0) := by
      split_ifs
      · exact hN.zero_mul_isBoundedUnder_le (hbdd _)
      · simp
    have h := tendsto_finsetSum (antidiagonal k) fun p _ ↦
      ((h₁ p).add (h₂ p)).add ((h₃ p).add (h₄ p))
    simp only [add_zero, Finset.sum_const_zero, ← mul_add] at h
    exact h.congr fun n ↦ (fluct_linStat_chebyshevC_add_two (hφ n) k).symm

end LinearStatistic

end TauCeti.Probability
