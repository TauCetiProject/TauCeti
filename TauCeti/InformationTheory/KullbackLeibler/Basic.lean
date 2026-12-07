/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Basic properties of Kullback–Leibler divergence

This file records general-purpose properties of log-likelihood ratios and Kullback–Leibler
divergence.

## Main results

* `MeasureTheory.Measure.llr_eq_log_real_div_real_singleton`: on a singleton of
  nonzero finite reference mass, the log-likelihood ratio is the logarithm of the quotient of
  the two real singleton masses.
* `MeasureTheory.Measure.klDiv_map_measurableEquiv`: relative entropy between σ-finite measures
  is invariant under a measurable equivalence.
* `MeasureTheory.Measure.toReal_klDiv_withDensity_ofReal`: the relative entropy of the measure
  with an a.e. nonnegative integrable real density `h` with respect to a finite measure is the
  integral of `InformationTheory.klFun ∘ h`.
* `TauCeti.integrable_llr_of_ae_le`: for finite measures `μ ≪ ν`, the log-likelihood ratio
  `llr μ ν` is `μ`-integrable as soon as it is bounded above by a `μ`-integrable function.
* `TauCeti.ae_llr_le_log_of_le_smul`, `TauCeti.klDiv_ne_top_of_le_smul`: for `μ ≤ c • ν`, the
  log-likelihood ratio is at most `log c` `μ`-almost everywhere, and for finite measures the
  relative entropy `klDiv μ ν` is finite.
* `TauCeti.klDiv_le_ofReal_log_of_le_smul`: for probability measures with `μ ≤ c • ν`, the
  relative entropy `klDiv μ ν` is at most `log c`.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- On a singleton of nonzero finite reference mass, the log-likelihood ratio is the
logarithm of the quotient of the two real singleton masses. -/
theorem llr_eq_log_real_div_real_singleton (π R : Measure α) [π.HaveLebesgueDecomposition R]
    (x : α)
    (hR : R {x} ≠ 0) (hRtop : R {x} ≠ ∞) :
    llr π R x = Real.log (π.real {x} / R.real {x}) := by
  rw [llr, rnDeriv_eq_measure_singleton_div hR hRtop, ENNReal.toReal_div]
  rw [Measure.real, Measure.real]

/-- Relative entropy between σ-finite measures is invariant under a measurable equivalence:
the Radon–Nikodym derivative is transported along the equivalence. -/
theorem klDiv_map_measurableEquiv (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (e : α ≃ᵐ β) : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  by_cases hac : μ ≪ ν
  swap
  · refine (klDiv_of_not_ac hac).symm ▸ klDiv_of_not_ac fun h ↦ hac ?_
    simpa [Measure.map_map e.symm.measurable e.measurable] using h.map e.symm.measurable
  have hllr : (fun x ↦ llr (μ.map e) (ν.map e) (e x)) =ᵐ[μ] llr μ ν :=
    hac.ae_le <| by
      filter_upwards [e.measurableEmbedding.rnDeriv_map μ ν] with x hx
      simp [llr, hx]
  have hint : Integrable (llr (μ.map e) (ν.map e)) (μ.map e) ↔ Integrable (llr μ ν) μ := by
    rw [integrable_map_equiv]
    exact integrable_congr hllr
  by_cases hi : Integrable (llr μ ν) μ
  · rw [klDiv_of_ac_of_integrable (hac.map e.measurable) (hint.2 hi),
      klDiv_of_ac_of_integrable hac hi, integral_map_equiv, integral_congr_ae hllr]
    simp [measureReal_def, e.map_apply]
  · rw [klDiv_of_not_integrable hi, klDiv_of_not_integrable (mt hint.1 hi)]

/-- The relative entropy of the measure with an a.e. nonnegative integrable real density `h` with
respect to a finite measure `μ` is `∫ (h log h + 1 - h) dμ`, the integral of
`InformationTheory.klFun ∘ h`. When this integral diverges, both sides are `0`. -/
theorem toReal_klDiv_withDensity_ofReal {μ : Measure α} [IsFiniteMeasure μ] {h : α → ℝ}
    (hh : 0 ≤ᵐ[μ] h) (hhi : Integrable h μ) :
    (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ).toReal = ∫ x, klFun (h x) ∂μ := by
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal hhi.2
  rw [toReal_klDiv_eq_integral_klFun (withDensity_absolutelyContinuous _ _)]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_withDensity₀ μ hhi.aemeasurable.ennreal_ofReal, hh] with x hx hx0
  rw [hx, ENNReal.toReal_ofReal hx0]

end MeasureTheory.Measure

namespace TauCeti

open Real

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ}

/-- For finite measures `μ ≪ ν`, an integrable upper bound on the log-likelihood ratio
`llr μ ν` makes it integrable. Its negative part needs no hypothesis: `log t ≥ 1 - t⁻¹` bounds it
below by `1 - dν/dμ`, which is `μ`-integrable since `ν` is finite. -/
theorem integrable_llr_of_ae_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, llr μ ν x ≤ g x) : Integrable (llr μ ν) μ := by
  refine integrable_of_le_of_le (measurable_llr μ ν).aestronglyMeasurable ?_ h
    ((integrable_const 1).sub (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ))) hg
  filter_upwards [Measure.inv_rnDeriv hμν, Measure.rnDeriv_pos hμν,
    hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hx hpos hlt
  rw [Pi.sub_apply, ← hx, Pi.inv_apply, ENNReal.toReal_inv]
  exact one_sub_inv_le_log_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)

/-- If `μ ≤ c • ν`, then `dμ/dν ≤ c`, so the log-likelihood ratio `llr μ ν` is at most `log c`
almost everywhere for `μ`. For `c = 0` the measure `μ` is zero and the claim is vacuous. -/
theorem ae_llr_le_log_of_le_smul [SigmaFinite ν] {c : ℝ≥0}
    (h : μ ≤ c • ν) : ∀ᵐ x ∂μ, llr μ ν x ≤ log c := by
  have : SigmaFinite μ := Measure.sigmaFinite_of_le (c • ν) h
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  have hrn : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≤ c := hac.ae_le <|
    Measure.rnDeriv_le_of_le_smul (c := (c : ℝ≥0∞)) (by rwa [ENNReal.smul_def] at h)
  filter_upwards [hrn, Measure.rnDeriv_pos hac] with x hx hpos
  rw [llr_def]
  exact log_le_log (ENNReal.toReal_pos hpos.ne' (hx.trans_lt ENNReal.coe_lt_top).ne)
    (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hx)

/-- **Finiteness of the relative entropy of a dominated law.** If the finite measure `μ` is at
most `c • ν` for a finite measure `ν`, then `klDiv μ ν` is finite. -/
theorem klDiv_ne_top_of_le_smul [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ≥0}
    (h : μ ≤ c • ν) : klDiv μ ν ≠ ∞ :=
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  klDiv_ne_top hac
    (integrable_llr_of_ae_le hac (integrable_const (log c)) (ae_llr_le_log_of_le_smul h))

/-- **Relative entropy of a dominated law.** If the probability measure `μ` is at most `c • ν`
for a probability measure `ν`, then `dμ/dν ≤ c`, so `klDiv μ ν ≤ log c`. For instance each
component of a uniform mixture of `M` laws has divergence at most `log M` from the mixture. -/
theorem klDiv_le_ofReal_log_of_le_smul [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0} (h : μ ≤ c • ν) : klDiv μ ν ≤ ENNReal.ofReal (log c) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  have hllr := ae_llr_le_log_of_le_smul h
  have hint := integrable_llr_of_ae_le hac (integrable_const (log c)) hllr
  rw [klDiv_of_ac_of_integrable hac hint]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using integral_mono_ae hint (integrable_const (log c)) hllr

end TauCeti
