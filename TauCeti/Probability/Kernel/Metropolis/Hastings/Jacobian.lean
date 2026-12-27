/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Probability.Kernel.Metropolis.Hastings
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Function.Jacobian.Involutive

/-!
# Metropolis–Hastings kernels with a differentiable involutive proposal

Let `f` be a differentiable involution of a finite-dimensional real normed space with an additive
Haar measure `μ`. The Jacobian factor of `f` with respect to `μ` is `|det f'|`, where `f'` is the
derivative of `f`. So for a measurable density `p` with finite values, the deterministic-proposal
kernel `Kernel.deterministicMetropolisHastings f` with acceptance probability
`min 1 (p (f x) * |det (f' x)| / p x)` is reversible with respect to `μ.withDensity p`
(`ProbabilityTheory.Kernel.isReversible_deterministicMetropolisHastings_of_differentiable`).

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numer. 27 (2018), §5, equation (5.6) and Proposition 5.1.
* K. Neklyudov, M. Welling, E. Egorov and D. Vetrov, *Involutive MCMC: a unifying framework*,
  ICML 2020, Proposition 2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Involutive Metropolis–Hastings for a differentiable involution.** Let `f` be a
differentiable involution of a finite-dimensional real normed space and `μ` an additive Haar
measure. For a measurable density `p` with finite values, accepting the proposal `f x` with
probability `min 1 (p (f x) * |det (f' x)| / p x)`, where `f'` is the derivative of `f`, gives a
kernel that is reversible with respect to `μ.withDensity p`. -/
theorem isReversible_deterministicMetropolisHastings_of_differentiable (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → E} {p : E → ℝ≥0∞} (hfd : Differentiable ℝ f)
    (hff : Function.Involutive f) (hp : Measurable p) (hp_top : ∀ x, p x ≠ ∞) :
    (deterministicMetropolisHastings f fun x ↦
      min 1 (p (f x) * ENNReal.ofReal |(fderiv ℝ f x).det| / p x)).IsReversible
        (μ.withDensity p) :=
  isReversible_deterministicMetropolisHastings_of_map_eq_withDensity hfd.continuous.measurable hff
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f))))
    (hfd.map_eq_withDensity_abs_det_fderiv_of_involutive μ hff) hp hp_top

end ProbabilityTheory.Kernel
