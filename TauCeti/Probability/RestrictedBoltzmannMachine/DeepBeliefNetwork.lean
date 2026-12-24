/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RestrictedBoltzmannMachine.Transpose

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# The greedy layer-wise bound for deep belief networks

A restricted Boltzmann machine `θ` with visible units `ι` and hidden units `κ` is a latent-variable
model for its visible configurations: the hidden configuration `h` is drawn from the hidden law
`hiddenLaw θ` and the visible configuration from the conditional law `visibleKernel θ h`, and the
conditional law `hiddenKernel θ v` of the hidden layer given `v` is the exact posterior. A deep
belief network keeps the visible kernel of the first machine and replaces its hidden law by a
better model `p'` of the hidden configurations, typically the visible law of a second machine
trained on samples of the hidden layer.

For a finite measure `q` on the visible configurations (the law of the data), the *aggregated
posterior* `q.bind (hiddenKernel θ)` is the law of the hidden configuration when `v` is drawn
from `q` and `h` from `hiddenKernel θ v`. The main result is Hinton, Osindero and Teh's guarantee
for the greedy training of deep belief networks: if `p'` charges every hidden configuration and
fits the aggregated posterior at least as well as the hidden law of the machine, in average
log-likelihood, then the model that draws `h` from `p'` and `v` from `visibleKernel θ h` has
average log-likelihood under `q` at least that of the machine.

The result rests on an evidence lower bound with the hidden kernel as recognition law. By
concavity of `log`, for every visible configuration `v` and with `Q = hiddenKernel θ v`,

    log (p'.bind (visibleKernel θ)) {v}
      ≥ ∑ h, Q {h} (log p' {h} + log (visibleKernel θ h) {v} - log Q {h}),

with equality for `p' = hiddenLaw θ` because `Q` is then the exact posterior. Subtracting the two
and integrating against `q` gives the difference of the two sides of the hypothesis.

When `p'` is the visible law of a second machine `θ'` on the hidden units, the hypothesis
compares `θ'` with the transposed machine `transposeParams θ`, whose visible law is the hidden
law of `θ`. This is the step of adding a layer to a deep belief network initialised with tied
weights.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.sum_hiddenKernel_mul_log_le_log_bind_visibleKernel`: the
  evidence lower bound, for the model with hidden law `p'`, with the hidden kernel of `θ` as
  recognition law.
* `TauCeti.RestrictedBoltzmannMachine.sum_hiddenKernel_mul_log_hiddenLaw_eq_log_visibleLaw`: the
  bound is an equality for the hidden law of `θ`.
* `TauCeti.RestrictedBoltzmannMachine.integral_log_visibleLaw_le_bind_visibleKernel`: replacing the
  hidden law by a law that fits the aggregated posterior at least as well does not decrease the
  average log-likelihood of the data.
* `TauCeti.RestrictedBoltzmannMachine.integral_log_visibleLaw_le_dbn`: adding a second machine
  that fits the aggregated posterior at least as well as the transposed machine does not decrease
  the average log-likelihood of the data.

## References

* G. E. Hinton, S. Osindero and Y.-W. Teh, *A fast learning algorithm for deep belief nets*,
  Neural Computation **18** (2006), 1527–1554, §4, eqs. (7)–(9) and footnote 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- **The evidence lower bound with the hidden kernel as recognition law.** For a finite measure
`p'` charging every hidden configuration and `Q = hiddenKernel θ v`, the log-mass of `v` under
the model `p'.bind (visibleKernel θ)` is at least
`∑ h, Q {h} * (log p' {h} + log (visibleKernel θ h) {v} - log Q {h})`. -/
theorem sum_hiddenKernel_mul_log_le_log_bind_visibleKernel [DecidableEq κ] (θ : Params ι κ)
    (p' : Measure (κ → Bool)) [IsFiniteMeasure p'] (hp' : ∀ h, 0 < p' {h}) (v : ι → Bool) :
    ∑ h, (hiddenKernel θ v).real {h} * (log (p'.real {h}) + log ((visibleKernel θ h).real {v}) -
        log ((hiddenKernel θ v).real {h})) ≤
      log ((p'.bind (visibleKernel θ)).real {v}) := by
  have hQ := hiddenKernel_real_singleton_pos θ v
  have hP (h : κ → Bool) := visibleKernel_real_singleton_pos θ h v
  have hp'r (h : κ → Bool) : 0 < p'.real {h} :=
    ENNReal.toReal_pos (hp' h).ne' (measure_ne_top _ _)
  -- Jensen's inequality for `log` with the weights `Q {h}` at the points
  -- `p' {h} * (visibleKernel θ h) {v} / Q {h}`.
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
    (w := fun h ↦ (hiddenKernel θ v).real {h})
    (p := fun h ↦ p'.real {h} * (visibleKernel θ h).real {v} / (hiddenKernel θ v).real {h})
    (fun h _ ↦ (hQ h).le) (by simp) (fun h _ ↦ div_pos (mul_pos (hp'r h) (hP h)) (hQ h))
  simp only [smul_eq_mul] at hJ
  calc
    _ = ∑ h, (hiddenKernel θ v).real {h} *
          log (p'.real {h} * (visibleKernel θ h).real {v} / (hiddenKernel θ v).real {h}) :=
      Finset.sum_congr rfl fun h _ ↦ by
        rw [log_div (mul_pos (hp'r h) (hP h)).ne' (hQ h).ne', log_mul (hp'r h).ne' (hP h).ne']
    _ ≤ _ := hJ
    _ = _ := by
      -- The mass of `v` under `p'.bind (visibleKernel θ)` is
      -- `∑ h, p' {h} * (visibleKernel θ h) {v}`.
      rw [Measure.bind_apply_real (visibleKernel θ).aemeasurable (measurableSet_singleton v)
        (ae_of_all _ fun _ ↦ measure_ne_top _ _), integral_fintype .of_finite]
      congr 1
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have := (hQ h).ne'
      simp only [smul_eq_mul]
      field_simp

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
measure on the visible configurations (the law of the data) and `p'` a finite measure charging
every hidden configuration that fits the aggregated posterior `q.bind (hiddenKernel θ)` at least
as well as the hidden law of `θ`, in average log-likelihood. Then the model that draws the hidden
configuration from `p'` and the visible one from the visible kernel of `θ` has average
log-likelihood under `q` at least that of the machine. -/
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
      _ ≤ _ := sub_le_sub_right (sum_hiddenKernel_mul_log_le_log_bind_visibleKernel θ p' hp' v) _
  -- Integrating the right side of `hpt` against `q` gives an integral against the aggregated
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
hidden units of `θ`. If `θ'` fits the aggregated posterior `q.bind (hiddenKernel θ)` at least as
well as the transposed machine `transposeParams θ`, in average log-likelihood, then the two-layer
deep belief network `(visibleLaw θ').bind (visibleKernel θ)` has average log-likelihood under `q`
at least that of `θ`. -/
theorem integral_log_visibleLaw_le_dbn (θ : Params ι κ) (θ' : Params κ κ')
    (q : Measure (ι → Bool)) [IsFiniteMeasure q]
    (hfit : ∫ h, log ((visibleLaw (transposeParams θ)).real {h}) ∂(q.bind (hiddenKernel θ)) ≤
      ∫ h, log ((visibleLaw θ').real {h}) ∂(q.bind (hiddenKernel θ))) :
    ∫ v, log ((visibleLaw θ).real {v}) ∂q ≤
      ∫ v, log (((visibleLaw θ').bind (visibleKernel θ)).real {v}) ∂q := by
  rw [visibleLaw_transposeParams] at hfit
  exact integral_log_visibleLaw_le_bind_visibleKernel θ q _ (visibleLaw_singleton_pos θ') hfit

end TauCeti.RestrictedBoltzmannMachine
