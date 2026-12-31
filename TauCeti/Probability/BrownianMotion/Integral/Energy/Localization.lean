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
A lower integral over the sample space is the supremum of those over the events that the integer
levels have not been reached before a fixed time
(`TauCeti.LocallyBrownianIntegrable.lintegral_eq_iSup_setLIntegral_energyLocalizer`).
No stochastic integral or usual augmentation is constructed.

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
filtration. The stopping times are increasing everywhere and tend to infinity almost surely. -/
theorem isLocalizingSequence_energyLocalizer (hH : LocallyBrownianIntegrable ℱ P H) :
    IsLocalizingSequence ℱ (fun n : ℕ ↦ nnvolume.energyLocalizer H ((n : ℝ≥0) + 1)) P where
  isStoppingTime n := hH.isStronglyPredictable.isStoppingTime_energyLocalizer nnvolume _
  mono := Eventually.of_forall fun ω ↦ (nnvolume.monotone_energyLocalizer H ω).comp
    (fun _ _ hij ↦ add_le_add (Nat.cast_le.mpr hij) le_rfl)
  tendsto_top := by
    filter_upwards [hH.ae_accumulatedEnergy_lt_top] with ω hω
    apply (nnvolume.tendsto_energyLocalizer H ω hω).comp
    exact tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop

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

/-- A lower integral is the supremum of the lower integrals over the events that the energy
localizer at the levels `n + 1` has not been reached before the time `T`. The integrand need not be
measurable. -/
theorem lintegral_eq_iSup_setLIntegral_energyLocalizer (hH : LocallyBrownianIntegrable ℱ P H)
    (T : ℝ≥0) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂P = ⨆ n : ℕ,
      ∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer H ((n : ℝ≥0) + 1) ω}, f ω ∂P := by
  have hU : ∀ᵐ ω ∂P, ω ∈
      ⋃ n : ℕ, {ω | (T : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer H ((n : ℝ≥0) + 1) ω} := by
    filter_upwards [hH.isLocalizingSequence_energyLocalizer.tendsto_top] with ω hω
    obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 hω T).exists
    exact mem_iUnion.2 ⟨n, hn.le⟩
  rw [← setLIntegral_iUnion_of_directed, Measure.restrict_eq_self_of_ae_mem hU]
  exact Monotone.directed_le fun m n hmn ω hω ↦ le_trans (α := WithTop ℝ≥0) hω
    (nnvolume.monotone_energyLocalizer H ω (by gcongr))

end TauCeti.LocallyBrownianIntegrable
