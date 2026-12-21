/-
Copyright (c) 2023 Rémy Degenne, 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Probability.Process.StoppedValue
import TauCeti.MeasureTheory.Function.ConditionalExpectation.StoppingTime
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable

/-!
# Countable-range stopping on raw filtrations

Stopping a martingale at a countable-range stopping time preserves the martingale property,
even when the time index itself is uncountable. No path regularity, completeness or right
continuity of the filtration is required. In particular this applies to discrete-grid stopping
times of continuous-time processes, as used in localization.

We first prove bounded optional sampling with conditioning at another countable-range time.
The stopped-process theorem follows by capping the stopping time at a deterministic horizon.
The values of a martingale at countable-range stopping times below one horizon are uniformly
integrable, also in `Lᵖ` when the value at the horizon is in `Lᵖ`; this is what is needed to pass to
limits of such times.
The martingale indicator-stopping theorem gives the form appearing in `ProbabilityTheory.IsStable`
and `ProbabilityTheory.Locally`, so countable-range stopping times can be used for localization:
paths stopped at the bottom time contribute zero, rather than their possibly nonzero initial value.
Countable-range stopping also preserves native local martingales, without assuming path
regularity. The proof commutes the two stops and their positive-time indicators, as in
Mathlib's `ProbabilityTheory.IsStable.locally`, using stability only at the given
countable-range stopping time.
All stopped values in the bounded sampling statements are at finite times; no terminal value
at infinity is asserted.

The optional-sampling argument adapts Rémy Degenne's
`MeasureTheory.Martingale.stoppedValue_min_ae_eq_condExp` in Mathlib's
`Probability/Martingale/OptionalSampling.lean`: countable-range measurable gluing replaces
its discrete-time measurability and integrability inputs, and conditioning at the second time
reduces to conditioning at the minimum of the two times by
`MeasureTheory.condExp_min_stopping_time_ae_eq_of_stronglyMeasurable`. The existing
countable-range conditional-expectation identities remain the sampling engine.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.3.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [IsFiniteMeasure μ] {ℱ : Filtration ι m} {X : ι → Ω → E} {τ σ : Ω → WithTop ι}

section Integrability

variable [FirstCountableTopology ι]

/-- A martingale evaluated at a bounded countable-range stopping time is integrable, even
when the time index is uncountable. -/
theorem Martingale.integrable_stoppedValue_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι}
    (hb : ∀ ω, τ ω ≤ T) : Integrable (stoppedValue X τ) μ :=
  integrable_condExp.congr
    (hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hb hc).symm

/-- The values of a martingale at countable-range stopping times bounded by a common `T` form a
uniformly `Lᵖ`-integrable family as soon as the value at `T` belongs to `Lᵖ`, for finite
`p ≥ 1`. -/
theorem Martingale.uniformIntegrable_stoppedValue_of_countable_range {κ : Type*}
    (hX : Martingale X ℱ μ) {ρ : κ → Ω → WithTop ι} (hρ : ∀ k, IsStoppingTime ℱ (ρ k))
    (hc : ∀ k, (range (ρ k)).Countable) {T : ι} (hb : ∀ k ω, ρ k ω ≤ T) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hT : MemLp (X T) p μ) :
    UniformIntegrable (fun k ↦ stoppedValue X (ρ k)) p μ :=
  (hT.uniformIntegrable_condExp hp hp_top fun k ↦ (hρ k).measurableSpace_le).ae_eq fun k ↦
    (hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hρ k) (hb k) (hc k)).symm

end Integrability

variable [SecondCountableTopology ι]

/-- Bounded optional sampling at two countable-range times on a possibly uncountable time
index: conditioning the value at `τ` on the information at `σ` gives the value at `σ ∧ τ`.
Only `τ` is required to be bounded. -/
theorem Martingale.stoppedValue_min_ae_eq_condExp_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hcτ : (range τ).Countable) (hcσ : (range σ).Countable) {T : ι}
    (hb : ∀ ω, τ ω ≤ T) :
    stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) =ᵐ[μ]
      μ[stoppedValue X τ | hσ.measurableSpace] := by
  have hcmin := hcσ.range_comp₂ hcτ min
  refine (hX.stoppedValue_ae_eq_condExp_of_le_of_countable_range hτ (hσ.min hτ)
    (fun _ ↦ min_le_right _ _) hb hcτ hcmin).trans ?_
  exact condExp_min_stopping_time_ae_eq_of_stronglyMeasurable hσ hτ
    (hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hτ hcτ)

/-- Stopping a martingale at a countable-range stopping time preserves the martingale
property in the original filtration. The time index may be uncountable; no path regularity
or usual-filtration hypotheses are imposed, and the stopping time may be unbounded. -/
theorem Martingale.stoppedProcess_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Martingale (stoppedProcess X τ) ℱ μ := by
  refine ⟨hX.stronglyAdapted.stoppedProcess_of_countable_range hτ hc, fun {s t} hst ↦ ?_⟩
  have hct := ((countable_singleton (t : WithTop ι)).mono range_const_subset).range_comp₂ hc min
  have hcs : (range (fun _ : Ω ↦ (s : WithTop ι))).Countable :=
    (countable_singleton _).mono range_const_subset
  have hmin : (fun ω ↦ min (s : WithTop ι) (min (t : WithTop ι) (τ ω))) =
      (fun ω ↦ min (s : WithTop ι) (τ ω)) := by
    ext ω
    rw [← min_assoc, min_eq_left (WithTop.coe_le_coe.2 hst)]
  rw [stoppedProcess_eq_stoppedValue]
  simpa only [hmin, IsStoppingTime.measurableSpace_const]
    using (hX.stoppedValue_min_ae_eq_condExp_of_countable_range
      ((isStoppingTime_const ℱ t).min hτ) (isStoppingTime_const ℱ s) hct hcs
      (fun _ ↦ min_le_left _ _)).symm

/-- The indicator-stopped form appearing in `ProbabilityTheory.IsStable` and
`ProbabilityTheory.Locally` for a countable-range stopping time. On paths stopped at the bottom
time the whole process is zero. -/
theorem Martingale.stoppedProcess_indicator_of_countable_range [OrderBot ι]
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Martingale (stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (X t)) τ) ℱ μ := by
  rw [stoppedProcess_indicator_comm']
  refine (hX.stoppedProcess_of_countable_range hτ hc).indicator (fun t ↦ ℱ.mono bot_le _ ?_)
  simpa only [Set.compl_ofPred, not_le, WithTop.coe_bot] using (hτ ⊥).compl

end MeasureTheory

namespace ProbabilityTheory.Locally

open MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [IsFiniteMeasure P] {ℱ : Filtration ι m} {X : ι → Ω → E}

/-- Countable-range stopping preserves native local martingales on a raw filtration.
The native positive-time indicator is retained, and no path regularity is required. -/
theorem martingale_stoppedProcess_indicator_of_countable_range
    (hX : Locally (fun Y ↦ MeasureTheory.Martingale Y ℱ P) ℱ X P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Locally (fun Y ↦ MeasureTheory.Martingale Y ℱ P) ℱ
      (MeasureTheory.stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (X t)) τ) P := by
  refine ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hm := (hX.stoppedProcess_localSeq n).stoppedProcess_indicator_of_countable_range hτ hc
  simpa only [MeasureTheory.stoppedProcess_indicator_comm', Set.indicator_indicator,
    MeasureTheory.stoppedProcess_stoppedProcess, Set.inter_comm, inf_comm] using hm

end ProbabilityTheory.Locally
