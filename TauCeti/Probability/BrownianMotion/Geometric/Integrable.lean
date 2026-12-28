/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.BrownianMotion.Integral.Exponential

/-!
# Expected square energy of geometric Brownian motion

Geometric Brownian motion driven by a predictable pre-Brownian process is a predictable
Brownian integrand with finite expected square energy on every finite horizon. Neither path
continuity nor increment independence from the filtration is needed. The initial value and
the drift and volatility are arbitrary deterministic real numbers, including zero.

This connects the geometric Brownian moment bounds to the expected-energy integration domain.
In particular it supplies the stock factor in a delta hedge's Brownian gains coefficient.
Predictability is explicit: almost-sure continuity of an adapted raw version alone does not
make that raw version predictable. The predictable Brownian replacement theorem can supply
this hypothesis without completing or changing the filtration.

The process is the exponential martingale times a deterministic factor that is bounded on bounded
time intervals, so the result follows from the one for the exponential martingale
(`ProbabilityTheory.IsPreBrownianReal.brownianIntegrable_exponentialMartingale`).

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  §3.2 and §5.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal

open TauCeti TauCeti.Probability

namespace MeasureTheory.IsStronglyPredictable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The geometric Brownian formula preserves predictability, without any assumption on
the law of the driving process. -/
theorem geometricBrownianMotion (hp : IsStronglyPredictable ℱ W) (s μ σ : ℝ) :
    IsStronglyPredictable ℱ (TauCeti.Probability.geometricBrownianMotion s μ σ W) := by
  have ht : IsStronglyPredictable ℱ (fun t _ ↦ s * exp (μ * t)) :=
    ((ℱ.measurable_fst_predictable.coe_nnreal_real.const_mul μ).exp.const_mul s).stronglyMeasurable
  have heq : TauCeti.Probability.geometricBrownianMotion s μ σ W =
      fun (t : ℝ≥0) ω ↦ s * exp (μ * t) * TauCeti.Probability.exponentialMartingale σ W t ω :=
    funext fun t ↦ funext (geometricBrownianMotion_eq_mul_exponentialMartingale s μ σ W t)
  rw [heq]
  exact ht.mul (hp.exponentialMartingale σ)

end MeasureTheory.IsStronglyPredictable

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Geometric Brownian motion with deterministic initial value has finite expected square
energy on each finite horizon. A predictable driving version gives literal predictability of
the integrand on the original filtration. No positivity or nonzero-volatility assumption is
needed. -/
theorem brownianIntegrable_geometricBrownianMotion (hW : IsPreBrownianReal W P)
    (hp : IsStronglyPredictable ℱ W)
    (s μ σ : ℝ) : BrownianIntegrable ℱ P (geometricBrownianMotion s μ σ W) := by
  -- This is the exponential martingale times the deterministic factor `s * exp (μ t)`, which is
  -- continuous and so bounded on `(0, T]`.
  have hK : IsStronglyPredictable ℱ (fun t _ ↦ s * exp (μ * t)) :=
    ((ℱ.measurable_fst_predictable.coe_nnreal_real.const_mul μ).exp.const_mul s).stronglyMeasurable
  have h := (hW.brownianIntegrable_exponentialMartingale hp σ).mul hK fun T ↦ ?_
  · simpa only [mul_comm, ← geometricBrownianMotion_eq_mul_exponentialMartingale] using h
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : Continuous fun t : ℝ≥0 ↦ s * exp (μ * t) := by fun_prop
  exact (hc.memLp_timeMeasure ∞ T).comp_fst P

end ProbabilityTheory.IsPreBrownianReal
