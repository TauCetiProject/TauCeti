/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Temporal.Compensator.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.RandomMeasure.PredictableUniqueness

/-!
# Uniqueness of compensators and stochastic intensities

A compensator of a temporal point process `N` in a filtration `𝓕` is determined by `N` up to an
event of probability zero, and so is a stochastic intensity up to a set of `dt P(dω) Q(dz)`-measure
zero. The measure `P` need only be σ-finite on the initial σ-algebra of `𝓕`, and no moments of `N`
are assumed.

## Main results

* `TauCeti.IsCompensator.ae_eq`: two compensators of the same process agree almost surely, as
  measures on `ℝ≥0 × E`, if the mark space `E` is countably generated.
* `TauCeti.HasStochasticIntensity.ae_eq`: two stochastic intensities of the same process, with
  respect to the same reference measure `Q` on the marks, agree almost everywhere.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes, Volume II*,
  second edition, Springer, 2008, Theorem 14.1.VII and Proposition 14.2.V.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {N : Ω → TemporalPointMeasure E}
  {A A' : Ω → MarkedLocallyFiniteMeasure ℝ≥0 E}

/-- A compensator almost surely has no mass at time `0`. -/
theorem IsCompensator.ae_measure_zero_prod_univ (h : IsCompensator P 𝓕 N A) :
    ∀ᵐ ω ∂P, (A ω : Measure (ℝ≥0 × E)) ({0} ×ˢ univ) = 0 := by
  have hS : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (univ : Set E)) :=
    (measurableSet_singleton 0).prod .univ
  have heq := h.lintegral_eq
    (H := fun q ↦ (({0} : Set ℝ≥0) ×ˢ (univ : Set E)).indicator 1 (q.1, q.2.2))
    (measurable_one.indicator hS).isPredictableIntegrand_deterministic
  simp only [Prod.mk.eta, lintegral_indicator_one hS, TemporalPointMeasure.measure_zero_prod_univ,
    lintegral_zero] at heq
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hS).comp
    (MarkedLocallyFiniteMeasure.measurable_iff.1 h.measurable))).1 heq.symm

/-- **Uniqueness of compensators.** Two compensators of the same temporal point process, in the same
filtration, agree almost surely as measures on `ℝ≥0 × E`. The space `E` of marks is countably
generated, and `P` is σ-finite on the initial σ-algebra. -/
theorem IsCompensator.ae_eq [MeasurableSpace.CountablyGenerated E] [SigmaFiniteFiltration P 𝓕]
    (h : IsCompensator P 𝓕 N A) (h' : IsCompensator P 𝓕 N A') : ∀ᵐ ω ∂P, A ω = A' ω := by
  have hIoi : MeasurableSet (Ioi (⊥ : ℝ≥0) ×ˢ (univ : Set E)) := measurableSet_Ioi.prod .univ
  have key := Kernel.ae_restrict_Ioi_bot_prod_eq_of_lintegral_predictable_eq (P := P) (𝓕 := 𝓕)
    (κ := ⟨fun ω ↦ (A ω : Measure (ℝ≥0 × E)),
      MarkedLocallyFiniteMeasure.measurable_iff.1 h.measurable⟩)
    (η := ⟨fun ω ↦ (A' ω : Measure (ℝ≥0 × E)),
      MarkedLocallyFiniteMeasure.measurable_iff.1 h'.measurable⟩)
    (fun B hB ↦ h.predictable hB) (fun B hB ↦ h'.predictable hB)
    (ae_of_all _ fun ω t ↦ ne_top_of_le_ne_top ((A ω).measure_prod_univ_lt_top isCompact_Icc).ne
      (measure_mono (prod_mono_left Ioc_subset_Icc_self)))
    (fun H hH ↦ by
      have hH' : IsPredictableIntegrand 𝓕 fun q : ℝ≥0 × Ω × E ↦
          (Ioi (⊥ : ℝ≥0) ×ˢ (univ : Set E)).indicator (fun p ↦ H (p.1, q.2.1, p.2))
            (q.1, q.2.2) := by
        rw [isPredictableIntegrand_iff] at hH ⊢
        exact hH.indicator
          (((𝓕.measurable_fst_predictable.comp measurable_fst).prodMk measurable_snd) hIoi)
      simp only [Kernel.coe_mk, ← lintegral_indicator hIoi]
      exact (h.lintegral_eq hH').symm.trans (h'.lintegral_eq hH'))
  -- The remaining times form the slice at time `0`, which neither measure charges.
  filter_upwards [key, h.ae_measure_zero_prod_univ, h'.ae_measure_zero_prod_univ] with ω hω h0 h0'
  have hcompl : (Ioi (⊥ : ℝ≥0) ×ˢ (univ : Set E))ᶜ = {0} ×ˢ univ := by
    ext p
    simp
  refine MarkedLocallyFiniteMeasure.ext ?_
  rw [← Measure.restrict_add_restrict_compl (μ := (A ω : Measure (ℝ≥0 × E))) hIoi,
    ← Measure.restrict_add_restrict_compl (μ := (A' ω : Measure (ℝ≥0 × E))) hIoi, hcompl,
    Measure.restrict_eq_zero.2 h0, Measure.restrict_eq_zero.2 h0']
  exact congrArg (· + 0) hω

variable {Q : Measure E} {lam lam' : ℝ≥0 × Ω × E → ℝ≥0∞}

/-- **Uniqueness of stochastic intensities.** Two stochastic intensities of the same temporal point
process, in the same filtration and with respect to the same measure `Q` on the marks, agree
`dt P(dω) Q(dz)`-almost everywhere. The space of marks is arbitrary. -/
theorem HasStochasticIntensity.ae_eq [SigmaFiniteFiltration P 𝓕]
    (h : HasStochasticIntensity P 𝓕 N Q lam) (h' : HasStochasticIntensity P 𝓕 N Q lam') :
    ∀ᵐ q ∂(nnvolume.prod (P.prod Q)), lam (q.1, q.2.1, q.2.2) = lam' (q.1, q.2.1, q.2.2) :=
  have := (hasStochasticIntensity_iff.1 h).1
  h.isPredictableIntegrand.ae_eq_of_forall_lintegral_mul_eq h'.isPredictableIntegrand
    fun _ hH ↦ (h.lintegral_eq hH).symm.trans (h'.lintegral_eq hH)

end TauCeti
