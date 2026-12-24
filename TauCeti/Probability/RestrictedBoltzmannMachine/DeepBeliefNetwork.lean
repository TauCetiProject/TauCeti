/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RestrictedBoltzmannMachine.Transpose

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.Probability.Kernel.Composition.TotalVariation

/-!
# The greedy layer-wise bound for deep belief networks

A deep belief network is trained one restricted Boltzmann machine at a time. After a machine
`θ` with visible units `ι` and hidden units `κ` has been fitted to a law of data `q`, its
visible kernel `visibleKernel θ` is kept as the generative map from the hidden layer to the data,
and its hidden law `hiddenLaw θ` is replaced by a better model of the hidden layer: a law `p'`
on the hidden configurations, typically the visible law of a second machine stacked on top. The
data then have the law `p'.bind (visibleKernel θ)`. Hinton, Osindero and Teh observed that this
cannot make the fit to the data worse, as long as `p'` models the *aggregated posterior*
`q.bind (hiddenKernel θ)`, the law of the hidden layer when the data are drawn from `q` and the
hidden units from their conditional law, at least as well as the hidden law of `θ` does.

The reason is the evidence lower bound. For a visible configuration `v`, the conditional law
`hiddenKernel θ v` is the exact posterior of the hidden layer under `θ`, so for any `p'`
charging every hidden configuration, Jensen's inequality gives
`log (visibleLaw θ){v} + ∑ h, (hiddenKernel θ v){h} (log p'{h} - log (hiddenLaw θ){h})
  ≤ log (p'.bind (visibleKernel θ)){v}`,
with equality when `p'` is the hidden law. Integrating against `q` turns the sum into the
difference of the average log-likelihoods of the aggregated posterior under `p'` and under the
hidden law.

Since the hidden law of `θ` is the visible law of the transposed machine `transposeParams θ`, a
second machine `θ'` initialized at `transposeParams θ` starts out with this difference zero, and
any training of `θ'` that improves its fit to the aggregated posterior improves the average
log-likelihood of the data under the two-layer network `(visibleLaw θ').bind (visibleKernel θ)`.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.log_visibleLaw_add_integral_le_log_bind_visibleKernel`:
  the evidence lower bound at one visible configuration.
* `TauCeti.RestrictedBoltzmannMachine.integral_log_visibleLaw_le_bind_visibleKernel`:
  replacing the hidden law by a law that fits the aggregated posterior at least as well does not
  decrease the average log-likelihood of the data.
* `TauCeti.RestrictedBoltzmannMachine.integral_log_visibleLaw_le_dbn`: adding a layer to a deep
  belief network, with a second machine that fits the aggregated posterior at least as well as
  the transposed machine, does not decrease the average log-likelihood of the data.

## References

* G. E. Hinton, S. Osindero and Y.-W. Teh, *A fast learning algorithm for deep belief nets*,
  Neural Computation **18** (2006), 1527–1554, §4, eqs. (7)–(9) and footnote 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- **The evidence lower bound at a visible configuration.** For a finite measure `p'` charging
every hidden configuration and a visible configuration `v`, the conditional law
`hiddenKernel θ v` is the exact posterior of the hidden layer under `θ`, and
`log (visibleLaw θ){v} + ∫ h, (log p'{h} - log (hiddenLaw θ){h}) ∂(hiddenKernel θ v)` is at most
the log-likelihood `log (p'.bind (visibleKernel θ)){v}` of `v` under the model that draws the
hidden configuration from `p'` and the visible one from `visibleKernel θ`. -/
theorem log_visibleLaw_add_integral_le_log_bind_visibleKernel (θ : Params ι κ)
    (p' : Measure (κ → Bool)) [IsFiniteMeasure p'] (hp' : ∀ h, p' {h} ≠ 0) (v : ι → Bool) :
    log ((visibleLaw θ).real {v}) +
        ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂(hiddenKernel θ v) ≤
      log ((p'.bind (visibleKernel θ)).real {v}) := by
  classical
  set Q : (κ → Bool) → ℝ := fun h ↦ (hiddenKernel θ v).real {h} with hQ_def
  have hQpos (h : κ → Bool) : 0 < Q h :=
    ENNReal.toReal_pos (hiddenKernel_singleton_pos θ v h).ne' (measure_ne_top _ _)
  have hQsum : ∑ h, Q h = 1 := by simp [hQ_def]
  have hPpos (h : κ → Bool) : 0 < (visibleKernel θ h).real {v} :=
    ENNReal.toReal_pos (visibleKernel_singleton_pos θ h v).ne' (measure_ne_top _ _)
  have hp'pos (h : κ → Bool) : 0 < p'.real {h} := ENNReal.toReal_pos (hp' h) (measure_ne_top _ _)
  have hw (h : κ → Bool) : 0 < p'.real {h} * (visibleKernel θ h).real {v} :=
    mul_pos (hp'pos h) (hPpos h)
  -- Jensen's inequality: the Gibbs inequality for the posterior `Q` against the joint weights.
  have hgibbs := neg_log_sum_le_sum_mul_log_div hw
    (mem_simplex_iff.2 ⟨fun h ↦ (hQpos h).le, hQsum⟩)
  rw [← Measure.measureReal_comp_apply_eq_sum _ _ (measurableSet_singleton v)] at hgibbs
  -- Bayes' rule: `p(v) Q(h) = p(h) p(v | h)`, both sides being the joint mass of `(v, h)`.
  have hterm (h : κ → Bool) :
      Q h * log (Q h / (p'.real {h} * (visibleKernel θ h).real {v})) =
        -(Q h * (log (p'.real {h}) - log ((hiddenLaw θ).real {h}))) -
          Q h * log ((visibleLaw θ).real {v}) := by
    have hbayes : (visibleLaw θ).real {v} * Q h =
        (hiddenLaw θ).real {h} * (visibleKernel θ h).real {v} := by
      simp only [hQ_def, measureReal_def, ← ENNReal.toReal_mul,
        ← jointLaw_singleton_eq_mul_hiddenKernel, ← jointLaw_singleton_eq_mul_visibleKernel]
    have hlog := congrArg log hbayes
    rw [log_mul (visibleLaw_real_singleton_pos θ v).ne' (hQpos h).ne',
      log_mul (hiddenLaw_real_singleton_pos θ h).ne' (hPpos h).ne'] at hlog
    rw [log_div (hQpos h).ne' (hw h).ne', log_mul (hp'pos h).ne' (hPpos h).ne']
    linear_combination Q h * hlog
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, hQsum, one_mul] at hgibbs
  rw [integral_fintype (Integrable.of_finite)]
  simp only [smul_eq_mul]
  linarith

/-- **The greedy step for deep belief networks** (Hinton–Osindero–Teh). Keep the visible kernel
of a restricted Boltzmann machine `θ` and replace its hidden law by a finite measure `p'` charging
every hidden configuration. If `p'` fits the aggregated posterior `q.bind (hiddenKernel θ)` of a
finite data law `q` at least as well as the hidden law of `θ` in average log-likelihood, then the
new model `p'.bind (visibleKernel θ)` has average log-likelihood under `q` at least that of the
visible law of `θ`. -/
theorem integral_log_visibleLaw_le_bind_visibleKernel (θ : Params ι κ) (q : Measure (ι → Bool))
    [IsFiniteMeasure q] (p' : Measure (κ → Bool)) [IsFiniteMeasure p'] (hp' : ∀ h, p' {h} ≠ 0)
    (hfit : ∫ h, log ((hiddenLaw θ).real {h}) ∂(q.bind (hiddenKernel θ)) ≤
      ∫ h, log (p'.real {h}) ∂(q.bind (hiddenKernel θ))) :
    ∫ v, log ((visibleLaw θ).real {v}) ∂q ≤
      ∫ v, log ((p'.bind (visibleKernel θ)).real {v}) ∂q := by
  -- The integral against the aggregated posterior is the iterated integral.
  have hbind : ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂(q.bind (hiddenKernel θ))
      = ∫ v, ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂(hiddenKernel θ v) ∂q := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp Integrable.of_finite,
      Kernel.const_apply]
  have hnonneg :
      0 ≤ ∫ v, ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂(hiddenKernel θ v) ∂q := by
    rw [← hbind, integral_sub Integrable.of_finite Integrable.of_finite]
    exact sub_nonneg.2 hfit
  calc ∫ v, log ((visibleLaw θ).real {v}) ∂q
      ≤ ∫ v, log ((visibleLaw θ).real {v}) ∂q +
          ∫ v, ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂(hiddenKernel θ v) ∂q :=
        le_add_of_nonneg_right hnonneg
    _ = ∫ v, (log ((visibleLaw θ).real {v}) +
          ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂(hiddenKernel θ v)) ∂q :=
        (integral_add Integrable.of_finite Integrable.of_finite).symm
    _ ≤ ∫ v, log ((p'.bind (visibleKernel θ)).real {v}) ∂q :=
        integral_mono Integrable.of_finite Integrable.of_finite
          (log_visibleLaw_add_integral_le_log_bind_visibleKernel θ p' hp')

/-- **Adding a layer to a deep belief network** (Hinton–Osindero–Teh). Let `θ'` be a second
restricted Boltzmann machine whose visible units are the hidden units of `θ`. If `θ'` fits the
aggregated posterior `q.bind (hiddenKernel θ)` of a finite data law `q` at least as well as the
transposed machine `transposeParams θ` in average log-likelihood, then the two-layer deep belief
network `(visibleLaw θ').bind (visibleKernel θ)` has average log-likelihood under `q` at least
that of `θ`. -/
theorem integral_log_visibleLaw_le_dbn (θ : Params ι κ) (θ' : Params κ κ')
    (q : Measure (ι → Bool)) [IsFiniteMeasure q]
    (hfit : ∫ h, log ((visibleLaw (transposeParams θ)).real {h}) ∂(q.bind (hiddenKernel θ)) ≤
      ∫ h, log ((visibleLaw θ').real {h}) ∂(q.bind (hiddenKernel θ))) :
    ∫ v, log ((visibleLaw θ).real {v}) ∂q ≤
      ∫ v, log (((visibleLaw θ').bind (visibleKernel θ)).real {v}) ∂q := by
  rw [visibleLaw_transposeParams] at hfit
  exact integral_log_visibleLaw_le_bind_visibleKernel θ q (visibleLaw θ')
    (fun h ↦ (visibleLaw_singleton_pos θ' h).ne') hfit

end TauCeti.RestrictedBoltzmannMachine
