/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RestrictedBoltzmannMachine.Transpose

import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Composition.TotalVariation

/-!
# The greedy layer-wise bound for deep belief networks

A restricted Boltzmann machine `θ` with visible units `ι` and hidden units `κ` is a latent-variable
model for its visible configurations: the hidden configuration `h` is drawn from the hidden law
`hiddenLaw θ` and the visible configuration from the conditional law `visibleKernel θ h`, and the
conditional law `hiddenKernel θ v` of the hidden layer given `v` is the exact posterior. A deep
belief network keeps the visible kernel of the first machine and replaces its hidden law by a
better model `p'` of the hidden configurations, typically the visible law of a second machine
trained on samples of the hidden layer.

For a finite measure `q` on the visible configurations, the *aggregated posterior*
`q.bind (hiddenKernel θ)` is the measure on the hidden configurations obtained by integrating
`hiddenKernel θ v` against `q`; when `q` is a probability measure (the law of the data), it is the
law of the hidden configuration when `v` is drawn from `q` and `h` from `hiddenKernel θ v`. The
main result is Hinton, Osindero and Teh's guarantee for the greedy training of deep belief
networks: if `p'` charges every hidden configuration and the integral of `log p' {h}` against the
aggregated posterior is at least that of the log-mass under the hidden law of the machine, then
the integral against `q` of the log-mass of `v` under the model that draws `h` from `p'` and `v`
from `visibleKernel θ h` is at least that of the log-mass under the visible law of the machine.
For probability measures these integrals are average log-likelihoods: a better fit of the
aggregated posterior gives a better fit of the data.

The result rests on the evidence lower bound. By the Gibbs inequality, for every visible
configuration `v` and every probability measure `Q` on the hidden configurations,

    log (p'.bind (visibleKernel θ)) {v}
      ≥ ∑ h, Q {h} (log p' {h} + log (visibleKernel θ h) {v} - log Q {h}),

and for `Q = hiddenKernel θ v` this is an equality when `p' = hiddenLaw θ`, because `Q` is then
the exact posterior. Subtracting the two
and integrating against `q` gives the difference of the two sides of the hypothesis.

When `p'` is the visible law of a second machine `θ'` on the hidden units, the hypothesis
compares `θ'` with the transposed machine `transposeParams θ`, whose visible law is the hidden
law of `θ`. This is the step of adding a layer to a deep belief network initialised with tied
weights.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.sum_mul_log_le_log_bind_visibleKernel`: the evidence lower
  bound, for the model with hidden law `p'` and an arbitrary recognition law `Q`.
* `TauCeti.RestrictedBoltzmannMachine.sum_hiddenKernel_mul_log_hiddenLaw_eq_log_visibleLaw`: with
  the hidden kernel of `θ` as recognition law, the bound is an equality for the hidden law of `θ`.
* `TauCeti.RestrictedBoltzmannMachine.integral_log_visibleLaw_le_bind_visibleKernel`: replacing the
  hidden law by a measure with at least as large an integrated log-mass under the aggregated
  posterior does not decrease the integrated log-mass of the data.
* `TauCeti.RestrictedBoltzmannMachine.integral_log_visibleLaw_le_dbn`: adding a second machine
  whose visible law has at least as large an integrated log-mass under the aggregated posterior as
  the transposed machine does not decrease the integrated log-mass of the data.

## References

* G. E. Hinton, S. Osindero and Y.-W. Teh, *A fast learning algorithm for deep belief nets*,
  Neural Computation **18** (2006), 1527–1554, §4, eqs. (7)–(9) and footnote 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- **The evidence lower bound.** For a finite measure `p'` charging every hidden configuration
and a probability measure `Q` on the hidden configurations (the recognition law), the log-mass of
`v` under the model `p'.bind (visibleKernel θ)` is at least
`∑ h, Q {h} * (log p' {h} + log (visibleKernel θ h) {v} - log Q {h})`. -/
theorem sum_mul_log_le_log_bind_visibleKernel [DecidableEq κ] (θ : Params ι κ)
    (p' : Measure (κ → Bool)) [IsFiniteMeasure p'] (hp' : ∀ h, 0 < p' {h})
    (Q : Measure (κ → Bool)) [IsProbabilityMeasure Q] (v : ι → Bool) :
    ∑ h, Q.real {h} * (log (p'.real {h}) + log ((visibleKernel θ h).real {v}) -
        log (Q.real {h})) ≤
      log ((p'.bind (visibleKernel θ)).real {v}) := by
  have hp'r (h : κ → Bool) : 0 < p'.real {h} :=
    ENNReal.toReal_pos (hp' h).ne' (measure_ne_top _ _)
  have hw (h : κ → Bool) : 0 < p'.real {h} * (visibleKernel θ h).real {v} :=
    mul_pos (hp'r h) (visibleKernel_real_singleton_pos θ h v)
  -- The Gibbs inequality with the weights `p' {h} * (visibleKernel θ h) {v}`, whose sum is the
  -- mass of `v` under `p'.bind (visibleKernel θ)`, at the point `Q` of the simplex.
  have hG := neg_log_sum_le_sum_mul_log_div hw (y := fun h ↦ Q.real {h})
    (mem_simplex_iff.2 ⟨fun h ↦ measureReal_nonneg, by simp [sum_measureReal_singleton]⟩)
  rw [Measure.measureReal_comp_apply_eq_sum p' (visibleKernel θ) (measurableSet_singleton v)]
  calc
    _ = -∑ h, Q.real {h} * log (Q.real {h} / (p'.real {h} * (visibleKernel θ h).real {v})) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rcases (measureReal_nonneg (μ := Q) (s := {h})).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [log_div h0.ne' (hw h).ne', log_mul (hp'r h).ne'
          (visibleKernel_real_singleton_pos θ h v).ne']
        ring
    _ ≤ _ := by linarith

/-- **The evidence lower bound is tight for the machine.** With `Q = hiddenKernel θ v`, the exact
posterior of the hidden layer given `v`,
`∑ h, Q {h} * (log (hiddenLaw θ) {h} + log (visibleKernel θ h) {v} - log Q {h})` is the log-mass
of `v` under the visible law. -/
theorem sum_hiddenKernel_mul_log_hiddenLaw_eq_log_visibleLaw [DecidableEq κ] (θ : Params ι κ)
    (v : ι → Bool) :
    ∑ h, (hiddenKernel θ v).real {h} * (log ((hiddenLaw θ).real {h}) +
        log ((visibleKernel θ h).real {v}) - log ((hiddenKernel θ v).real {h})) =
      log ((visibleLaw θ).real {v}) := by
  have hterm (h : κ → Bool) : log ((hiddenLaw θ).real {h}) + log ((visibleKernel θ h).real {v}) -
      log ((hiddenKernel θ v).real {h}) = log ((visibleLaw θ).real {v}) := by
    have hbayes : (hiddenLaw θ).real {h} * (visibleKernel θ h).real {v} =
        (visibleLaw θ).real {v} * (hiddenKernel θ v).real {h} := by
      simp only [measureReal_def, ← ENNReal.toReal_mul, ← jointLaw_singleton_eq_mul_hiddenKernel,
        ← jointLaw_singleton_eq_mul_visibleKernel]
    rw [← log_mul (hiddenLaw_real_singleton_pos θ h).ne'
      (visibleKernel_real_singleton_pos θ h v).ne', hbayes,
      log_mul (visibleLaw_real_singleton_pos θ v).ne' (hiddenKernel_real_singleton_pos θ v h).ne',
      add_sub_cancel_right]
  simp only [hterm, ← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ,
    probReal_univ, one_mul]

/-- **The greedy step for deep belief networks** (Hinton–Osindero–Teh). Let `q` be a finite
measure on the visible configurations and `p'` a finite measure charging every hidden
configuration such that the integral of `log p' {h}` against the aggregated posterior
`q.bind (hiddenKernel θ)` is at least that of `log (hiddenLaw θ) {h}`. Then the integral against
`q` of the log-mass of `v` under `p'.bind (visibleKernel θ)` is at least that of
`log (visibleLaw θ) {v}`. When `q` is the law of the data and `p'` a probability measure, this
says that the model drawing the hidden configuration from `p'` and the visible one from the
visible kernel of `θ` has average log-likelihood at least that of the machine. -/
theorem integral_log_visibleLaw_le_bind_visibleKernel (θ : Params ι κ) (q : Measure (ι → Bool))
    [IsFiniteMeasure q] (p' : Measure (κ → Bool)) [IsFiniteMeasure p'] (hp' : ∀ h, 0 < p' {h})
    (hfit : ∫ h, log ((hiddenLaw θ).real {h}) ∂(q.bind (hiddenKernel θ)) ≤
      ∫ h, log (p'.real {h}) ∂(q.bind (hiddenKernel θ))) :
    ∫ v, log ((visibleLaw θ).real {v}) ∂q ≤
      ∫ v, log ((p'.bind (visibleKernel θ)).real {v}) ∂q := by
  classical
  -- Subtracting the tight bound for the hidden law of `θ` from the bound for `p'`.
  have hpt (v : ι → Bool) :
      ∑ h, (hiddenKernel θ v).real {h} * (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ≤
        log ((p'.bind (visibleKernel θ)).real {v}) - log ((visibleLaw θ).real {v}) := by
    rw [← sum_hiddenKernel_mul_log_hiddenLaw_eq_log_visibleLaw θ v]
    calc
      _ = ∑ h, (hiddenKernel θ v).real {h} * (log (p'.real {h}) +
            log ((visibleKernel θ h).real {v}) - log ((hiddenKernel θ v).real {h})) -
          ∑ h, (hiddenKernel θ v).real {h} * (log ((hiddenLaw θ).real {h}) +
            log ((visibleKernel θ h).real {v}) - log ((hiddenKernel θ v).real {h})) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun h _ ↦ by ring
      _ ≤ _ := sub_le_sub_right
        (sum_mul_log_le_log_bind_visibleKernel θ p' hp' (hiddenKernel θ v) v) _
  -- Integrating the left side of `hpt` against `q` gives an integral against the aggregated
  -- posterior.
  have hagg : ∫ v, ∑ h, (hiddenKernel θ v).real {h} *
        (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂q =
      ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂(q.bind (hiddenKernel θ)) := by
    rw [Measure.integral_bind (hiddenKernel θ).aemeasurable .of_finite]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [integral_fintype .of_finite]
    simp only [smul_eq_mul]
  have hgap : 0 ≤ ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h}))
      ∂(q.bind (hiddenKernel θ)) := by
    rw [integral_sub .of_finite .of_finite]
    exact sub_nonneg.2 hfit
  calc
    _ ≤ ∫ v, log ((visibleLaw θ).real {v}) ∂q +
          ∫ h, (log (p'.real {h}) - log ((hiddenLaw θ).real {h})) ∂(q.bind (hiddenKernel θ)) :=
      le_add_of_nonneg_right hgap
    _ = ∫ v, (log ((visibleLaw θ).real {v}) + ∑ h, (hiddenKernel θ v).real {h} *
          (log (p'.real {h}) - log ((hiddenLaw θ).real {h}))) ∂q := by
      rw [← hagg, integral_add .of_finite .of_finite]
    _ ≤ _ := integral_mono .of_finite .of_finite fun v ↦ by linarith [hpt v]

/-- **Adding a layer to a deep belief network** (Hinton–Osindero–Teh). Let `q` be a finite
measure on the visible configurations of `θ` and `θ'` a second machine whose visible units are the
hidden units of `θ`. If the integral of the log-mass under the visible law of `θ'` against the
aggregated posterior `q.bind (hiddenKernel θ)` is at least that under the visible law of the
transposed machine `transposeParams θ`, then the integral against `q` of the log-mass under the
two-layer deep belief network `(visibleLaw θ').bind (visibleKernel θ)` is at least that under the
visible law of `θ`. When `q` is the law of the data, these integrals are average
log-likelihoods. -/
theorem integral_log_visibleLaw_le_dbn (θ : Params ι κ) (θ' : Params κ κ')
    (q : Measure (ι → Bool)) [IsFiniteMeasure q]
    (hfit : ∫ h, log ((visibleLaw (transposeParams θ)).real {h}) ∂(q.bind (hiddenKernel θ)) ≤
      ∫ h, log ((visibleLaw θ').real {h}) ∂(q.bind (hiddenKernel θ))) :
    ∫ v, log ((visibleLaw θ).real {v}) ∂q ≤
      ∫ v, log (((visibleLaw θ').bind (visibleKernel θ)).real {v}) ∂q := by
  rw [visibleLaw_transposeParams] at hfit
  exact integral_log_visibleLaw_le_bind_visibleKernel θ q _ (visibleLaw_singleton_pos θ') hfit

end TauCeti.RestrictedBoltzmannMachine
