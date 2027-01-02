/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.EnergyLocalizer
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
public import Mathlib.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StochasticInterval

/-!
# Closed-level energy localization of Brownian integrands

Stop the finite-energy cutoff of a predictable integrand at the first closed-level hit of
its repaired energy clock. The resulting integrand is Brownian integrable under a finite
sample measure: its pathwise square energy is bounded by the level, hence its expected
square energy is finite. These stopping times belong to the original raw filtration.

For locally Brownian-integrable inputs, the integer levels form a native localizing sequence.
On one common sample-full event the stopped cutoffs eventually agree with the original
integrand on every finite horizon, and the original integrand cut off at a level is Brownian
integrable (`TauCeti.LocallyBrownianIntegrable.brownianIntegrable_ite_le_energyLocalizer`).
No stochastic integral or usual augmentation is constructed.

Almost every path of the time integral of a locally Brownian-integrable integrand is continuous
(`TauCeti.LocallyBrownianIntegrable.ae_continuous_integral_timeMeasure`).

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}

/-- The finite-energy cutoff stopped at a closed-level energy hit is Brownian integrable,
even without any moment or local-integrability assumption on the original integrand. -/
theorem MeasureTheory.IsStronglyPredictable.brownianIntegrable_ite_le_energyLocalizer
    [IsFiniteMeasure P] (hH : IsStronglyPredictable ℱ H) (C : ℝ≥0) :
    TauCeti.BrownianIntegrable ℱ P (fun t ω ↦
      if (t : WithTop ℝ≥0) ≤ TauCeti.nnvolume.energyLocalizer H C ω then
        TauCeti.nnvolume.finiteEnergyCutoff H t ω else 0) := by
  have hp := (hH.finiteEnergyCutoff TauCeti.nnvolume).ite_le
    (hH.isStoppingTime_energyLocalizer TauCeti.nnvolume C)
  refine ⟨hp, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, NNReal.coe_zero,
    ← TauCeti.nnvolume_def]
  have hm := (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (TauCeti.nnvolume.restrict (Ioc 0 T)).prod P)
  rw [hm.memLp_two_iff_lintegral_enorm_sq_lt_top]
  calc
    _ = ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖if (t : WithTop ℝ≥0) ≤
        TauCeti.nnvolume.energyLocalizer H C ω then
          TauCeti.nnvolume.finiteEnergyCutoff H t ω else 0‖ₑ ^ 2 ∂TauCeti.nnvolume ∂P :=
      lintegral_prod_symm _ (hm.eNorm.pow_const 2)
    _ ≤ ∫⁻ _ : Ω, (C : ℝ≥0∞) ∂P :=
      lintegral_mono (TauCeti.nnvolume.setLIntegral_enorm_sq_ite_le_energyLocalizer_le H C T)
    _ < ∞ := by simp [ENNReal.mul_lt_top, measure_lt_top]

namespace TauCeti.LocallyBrownianIntegrable

/-- The original accumulated energy is finite on all finite horizons on one common
sample-full event. This uses the lower square integral, not a Bochner fallback value. -/
theorem ae_accumulatedEnergy_lt_top (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, nnvolume.accumulatedEnergy H T ω < ∞ := by
  filter_upwards [hH.ae_memLp] with ω hω T
  have hfinite := (hω T).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.mp (hω T)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hfinite
  simpa only [nnvolume.accumulatedEnergy_eq_setLIntegral_Ioc] using hfinite

/-- Positive integer closed energy levels yield a native localizing sequence on the raw
filtration. -/
theorem isLocalizingSequence_energyLocalizer (hH : LocallyBrownianIntegrable ℱ P H) :
    IsLocalizingSequence ℱ (fun n : ℕ ↦ nnvolume.energyLocalizer H ((n : ℝ≥0) + 1)) P :=
  hH.isStronglyPredictable.isLocalizingSequence_energyLocalizer nnvolume
    hH.ae_accumulatedEnergy_lt_top (Nat.mono_cast.add_const 1)
    (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

/-- On one sample-full event and each finite horizon, the closed-level stopped cutoffs
eventually recover the original integrand everywhere on that horizon. -/
theorem ae_eventually_ite_le_energyLocalizer_eqOn (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      EqOn (fun t : ℝ≥0 ↦ if (t : WithTop ℝ≥0) ≤
        nnvolume.energyLocalizer H ((n : ℝ≥0) + 1) ω then
        nnvolume.finiteEnergyCutoff H t ω else 0) (fun t ↦ H t ω) (Iic T) := by
  filter_upwards [hH.ae_accumulatedEnergy_lt_top,
    hH.isLocalizingSequence_energyLocalizer.tendsto_top] with ω hfinite hlim T
  filter_upwards [(WithTop.tendsto_nhds_top_iff _).mp hlim T] with n hn
  intro t ht
  have htime : t ≤ T := ht
  have hle : (t : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer H ((n : ℝ≥0) + 1) ω :=
    (WithTop.coe_le_coe.mpr htime).trans hn.le
  simpa only [ite_eq_left hle] using nnvolume.finiteEnergyCutoff_eqOn (hfinite T) ht

/-- Under a finite sample measure, a locally Brownian-integrable integrand cut off at a
closed-level energy hit is Brownian integrable, without repairing its infinite-energy paths. -/
theorem brownianIntegrable_ite_le_energyLocalizer [IsFiniteMeasure P]
    (hH : LocallyBrownianIntegrable ℱ P H) (C : ℝ≥0) :
    BrownianIntegrable ℱ P fun t ω ↦
      if (t : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer H C ω then H t ω else 0 := by
  refine (hH.isStronglyPredictable.brownianIntegrable_ite_le_energyLocalizer C).congr
    (hH.isStronglyPredictable.ite_le
      (hH.isStronglyPredictable.isStoppingTime_energyLocalizer nnvolume C)) fun T ↦ ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hH.ae_accumulatedEnergy_lt_top] with p hp
  simp only [Function.uncurry, nnvolume.finiteEnergyCutoff_of_lt_top (hp p.1)]

/-- Almost every path of the time integral `t ↦ ∫ s, H s ω ∂TauCeti.Probability.timeMeasure t` of
a locally Brownian-integrable integrand is continuous. -/
theorem ae_continuous_integral_timeMeasure (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ ∫ s, H s ω ∂TauCeti.Probability.timeMeasure t := by
  filter_upwards [hH.ae_memLp_timeMeasure] with ω hω
  exact Probability.continuous_integral_timeMeasure fun T ↦ (hω T).integrable one_le_two

/-- On one sample-full event, the elapsed Bochner square energy
`t ↦ ∫ s, H s ω ^ 2 ∂TauCeti.Probability.timeMeasure t` has continuous paths. -/
theorem ae_continuous_integral_sq_timeMeasure (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ ∫ s, H s ω ^ 2 ∂TauCeti.Probability.timeMeasure t := by
  filter_upwards [hH.ae_memLp_timeMeasure] with ω hω
  exact Probability.continuous_integral_timeMeasure fun T ↦ (hω T).integrable_sq

/-- On one sample-full event, the elapsed Bochner square energy
`t ↦ ∫ s, H s ω ^ 2 ∂TauCeti.Probability.timeMeasure t` is nondecreasing. -/
theorem ae_monotone_integral_sq_timeMeasure (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ ∫ s, H s ω ^ 2 ∂TauCeti.Probability.timeMeasure t := by
  filter_upwards [hH.ae_accumulatedEnergy_lt_top] with ω hfin s t hst
  dsimp only
  rw [hH.isStronglyPredictable.integral_sq_timeMeasure_eq_toReal_accumulatedEnergy,
    hH.isStronglyPredictable.integral_sq_timeMeasure_eq_toReal_accumulatedEnergy]
  exact ENNReal.toReal_mono (hfin t).ne (nnvolume.monotone_accumulatedEnergy H ω hst)

end TauCeti.LocallyBrownianIntegrable
