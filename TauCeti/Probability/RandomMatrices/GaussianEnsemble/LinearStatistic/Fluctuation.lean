/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.TemperateGrowth
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Mean

/-!
# The variance of polynomial linear statistics of the Gaussian ensembles

For a real polynomial `p` and a Gaussian ensemble `H` of dimension `N`, the gradient of `tr p(H)` in
the standard Gaussian coordinates has squared length `κ N⁻¹ tr p'(H)²`, with `κ = 2` for the real
symmetric ensemble `β = 1` and `κ = 1` for the complex Hermitian one. The Gaussian Poincaré
inequality therefore bounds the variance of `tr p(H)` by `κ E[N⁻¹ tr p'(H)²]`
(`TauCeti.Probability.variance_re_trace_aeval_gaussianEnsemble_le`). This normalized mean converges
as `N → ∞`, to `κ ∫ p'² dσ` with `σ` the standard semicircle law, so the variances are bounded in
`N` (`TauCeti.Probability.exists_forall_variance_re_trace_aeval_gaussianEnsemble_le`), and so are
the mean absolute deviations
(`TauCeti.Probability.exists_forall_integral_abs_re_trace_aeval_gaussianEnsemble_sub_le`): the sum
`tr p(H)` of `N` terms fluctuates on the scale `1` and not `√N`, because of the repulsion of the
eigenvalues.

## References

* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probability
  Theory and Related Fields 143 (2009), 1–40.
-/

public section

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability

variable {β n : ℕ}

/-- **The variance of a polynomial linear statistic.** For the Gaussian ensemble `H` of dimension
`n` and a real polynomial `p`, `Var tr p(H) ≤ κ E[n⁻¹ tr p'(H)²]`, where `κ = 2` for the real
symmetric ensemble `β = 1` and `κ = 1` for the complex Hermitian one. This is the Gaussian Poincaré
inequality. -/
theorem variance_re_trace_aeval_gaussianEnsemble_le (p : ℝ[X]) :
    Var[fun g ↦ (aeval (gaussianEnsemble β n g) p).trace.re;
        Measure.pi fun _ ↦ gaussianReal 0 1] ≤
      (if β = 1 then 2 else 1) * ((n : ℝ)⁻¹ *
        ∫ g, (aeval (gaussianEnsemble β n g) (derivative p ^ 2)).trace.re
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  have hF := hasTemperateGrowth_re_trace_aeval_gaussianEnsemble (β := β) (n := n) p
  refine hF.variance_pi_gaussianReal_le.trans_eq ?_
  rw [← integral_finsetSum _ fun ab _ ↦
    ((hF.fderiv_apply (Pi.single ab 1)).fun_pow 2).integrable_of_isGaussian _]
  simp only [fderiv_re_trace_aeval_gaussianEnsemble_apply, sq,
    sum_re_trace_aeval_mul_gaussianEnsemble_single, integral_const_mul]

/-- The variance of a polynomial linear statistic of the Gaussian ensembles is bounded uniformly in
the dimension: the fluctuations of `tr p(H)` are not normalized. -/
theorem exists_forall_variance_re_trace_aeval_gaussianEnsemble_le (β : ℕ) (p : ℝ[X]) :
    ∃ C, ∀ n : ℕ, Var[fun g ↦ (aeval (gaussianEnsemble β (n + 1) g) p).trace.re;
      Measure.pi fun _ ↦ gaussianReal 0 1] ≤ C := by
  obtain ⟨C, hC⟩ := ((tendsto_inv_mul_integral_re_trace_aeval_gaussianEnsemble β
    (derivative p ^ 2)).const_mul (if β = 1 then 2 else 1 : ℝ)).bddAbove_range
  exact ⟨C, fun n ↦ (variance_re_trace_aeval_gaussianEnsemble_le p).trans (hC ⟨n, rfl⟩)⟩

/-- The mean absolute deviation of a polynomial linear statistic of the Gaussian ensembles is
bounded uniformly in the dimension, by the square root of a bound for the variances. -/
theorem exists_forall_integral_abs_re_trace_aeval_gaussianEnsemble_sub_le (β : ℕ) (p : ℝ[X]) :
    ∃ C, ∀ n : ℕ, ∫ g, |(aeval (gaussianEnsemble β (n + 1) g) p).trace.re -
        ∫ g', (aeval (gaussianEnsemble β (n + 1) g') p).trace.re
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)| ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_variance_re_trace_aeval_gaussianEnsemble_le β p
  exact ⟨√C, fun n ↦ (integral_abs_sub_integral_le_sqrt_variance
    ((hasTemperateGrowth_re_trace_aeval_gaussianEnsemble p).memLp_of_isGaussian _
      ENNReal.ofNat_ne_top)).trans (Real.sqrt_le_sqrt (hC n))⟩

end TauCeti.Probability
