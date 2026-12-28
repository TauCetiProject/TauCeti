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
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Probability.Process.StoppedValue.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.Probability.Process.Stopping

/-!
# Countable-range stopping on raw filtrations

Stopping a martingale at a countable-range stopping time preserves the martingale property,
even when the time index itself is uncountable. No path regularity, completeness or right
continuity of the filtration is required. In particular this applies to discrete-grid stopping
times of continuous-time processes, as used in localization.

We first prove bounded optional sampling with conditioning at another countable-range time.
The stopped-process theorem follows by capping the stopping time at a deterministic horizon.
The values of a martingale at countable-range stopping times `ρ k ≤ T k` are uniformly integrable
in `Lᵖ` when the values at the horizons `T k` are; this is what is needed to pass to limits of such
times. For one horizon `T` it suffices that the value at `T` is in `Lᵖ`. A variable known at a
countable-range stopping time is orthogonal to the increment of the martingale from this time to a
later bounded one
(`MeasureTheory.Martingale.integral_smul_stoppedValue_sub_stoppedValue_eq_zero_of_countable_range`).
If `σ ≤ τ` are two such times, `τ` is bounded and `X_τ ∈ L²`, then
`E (‖X_τ‖ - ‖X_σ‖)² ≤ E[‖X_τ‖² - ‖X_σ‖²]`, for values in a Banach space and a finite measure
(`MeasureTheory.Martingale.integral_sq_norm_sub_norm_stoppedValue_le_of_countable_range`).
The martingale indicator-stopping theorem gives the form appearing in `ProbabilityTheory.IsStable`
and `ProbabilityTheory.Locally`, so countable-range stopping times can be used for localization:
paths stopped at the bottom time contribute zero, rather than their possibly nonzero initial value.
Under a finite measure it makes no difference for the martingale property whether a function is
applied before or after this stopping, even if it does not vanish at zero
(`MeasureTheory.martingale_stopIndicator_comp_iff`).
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

omit [IsFiniteMeasure μ] in
/-- The values of a martingale at countable-range stopping times `ρ k ≤ T k` form a uniformly
`Lᵖ`-integrable family as soon as the values at the horizons `T k` do, for finite `p ≥ 1`. For a
common horizon `T` this means that the value at `T` belongs to `Lᵖ`
(`MeasureTheory.uniformIntegrable_const`). The measure is only assumed σ-finite at every time of the
filtration. -/
theorem Martingale.uniformIntegrable_stoppedValue_of_countable_range
    [SigmaFiniteFiltration μ ℱ] {κ : Type*} (hX : Martingale X ℱ μ)
    {ρ : κ → Ω → WithTop ι} (hρ : ∀ k, IsStoppingTime ℱ (ρ k))
    (hc : ∀ k, (range (ρ k)).Countable) {T : κ → ι} (hb : ∀ k ω, ρ k ω ≤ T k) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hT : UniformIntegrable (fun k ↦ X (T k)) p μ) :
    UniformIntegrable (fun k ↦ stoppedValue X (ρ k)) p μ :=
  have (k : κ) := (hρ k).sigmaFinite_stopping_time_of_countable_range (μ := μ) (hc k)
  (hT.of_isRelativeCondExp (fun k ↦ (hρ k).measurableSpace_le)
    (fun k ↦ (hX.integrable (T k)).isRelativeCondExp_condExp (hm := (hρ k).measurableSpace_le))
    hp hp_top).ae_eq fun k ↦
    (hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hρ k) (hb k) (hc k)).symm

end Integrability

omit [CompleteSpace E] in
/-- Let `σ ≤ τ` be countable-range stopping times with `τ` bounded. The integral of a real variable
`ξ` known at time `σ` times the increment of a martingale from `σ` to `τ` is zero. If the product is
not integrable, or if the codomain is not complete, the integral is zero by convention. -/
theorem Martingale.integral_smul_stoppedValue_sub_stoppedValue_eq_zero_of_countable_range
    [FirstCountableTopology ι] (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hσ : IsStoppingTime ℱ σ) (hστ : σ ≤ τ)
    (hcτ : (range τ).Countable) (hcσ : (range σ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T)
    {ξ : Ω → ℝ} (hξ : AEStronglyMeasurable[hσ.measurableSpace] ξ μ) :
    ∫ ω, ξ ω • (stoppedValue X τ ω - stoppedValue X σ ω) ∂μ = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp (ContinuousLinearMap.lsmul ℝ ℝ)
    hσ.measurableSpace_le hξ (hX.integrable_stoppedValue_of_countable_range hτ hcτ hb)]
  refine integral_congr_ae ?_
  filter_upwards [hX.stoppedValue_ae_eq_condExp_of_le_of_countable_range hτ hσ hστ hb hcτ hcσ]
    with ω hω
  rw [hω, ContinuousLinearMap.lsmul_apply]

/-- For a martingale `X` with values in a Banach space and countable-range stopping times `σ ≤ τ`
with `τ` bounded, if `X_τ` is square integrable, then
`E (‖X_τ‖ - ‖X_σ‖)² ≤ E[‖X_τ‖² - ‖X_σ‖²]`. No path regularity is needed. -/
theorem Martingale.integral_sq_norm_sub_norm_stoppedValue_le_of_countable_range
    [FirstCountableTopology ι] (hX : Martingale X ℱ μ) (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) (hστ : σ ≤ τ) (hcσ : (range σ).Countable)
    (hcτ : (range τ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T) (hτ2 : MemLp (stoppedValue X τ) 2 μ) :
    ∫ ω, (‖stoppedValue X τ ω‖ - ‖stoppedValue X σ ω‖) ^ 2 ∂μ ≤
      ∫ ω, (‖stoppedValue X τ ω‖ ^ 2 - ‖stoppedValue X σ ω‖ ^ 2) ∂μ := by
  have heq := hX.stoppedValue_ae_eq_condExp_of_le_of_countable_range hτ hσ hστ hb hcτ hcσ
  have hσ2 : MemLp (stoppedValue X σ) 2 μ :=
    (hτ2.condExp (m := hσ.measurableSpace) one_le_two).ae_eq heq.symm
  have hm := (hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hσ hcσ).norm
  have hprod : Integrable (fun ω ↦ ‖stoppedValue X σ ω‖ * ‖stoppedValue X τ ω‖) μ :=
    hσ2.norm.integrable_mul hτ2.norm
  -- by optional sampling and conditional Jensen, `‖X_σ‖ ≤ E[‖X_τ‖ | ℱ_σ]`
  have hle : (fun ω ↦ ‖stoppedValue X σ ω‖ ^ 2) ≤ᵐ[μ]
      μ[fun ω ↦ ‖stoppedValue X σ ω‖ * ‖stoppedValue X τ ω‖ | hσ.measurableSpace] := by
    filter_upwards [heq, norm_condExp_le (μ := μ) (m := hσ.measurableSpace) (stoppedValue X τ),
      condExp_mul_of_stronglyMeasurable_left hm hprod (hτ2.integrable one_le_two).norm]
      with ω h1 h2 h3
    refine le_of_le_of_eq ?_ h3.symm
    rw [Pi.mul_apply, sq]
    exact mul_le_mul_of_nonneg_left (h1 ▸ h2) (norm_nonneg _)
  have h0 := integral_mono_ae hσ2.norm.integrable_sq integrable_condExp hle
  rw [integral_condExp hσ.measurableSpace_le] at h0
  have hs := hσ2.norm.integrable_sq
  have ht := hτ2.norm.integrable_sq
  have hts : Integrable (fun ω ↦ ‖stoppedValue X τ ω‖ ^ 2 + ‖stoppedValue X σ ω‖ ^ 2) μ := ht.add hs
  have e (ω : Ω) : (‖stoppedValue X τ ω‖ - ‖stoppedValue X σ ω‖) ^ 2 =
      ‖stoppedValue X τ ω‖ ^ 2 + ‖stoppedValue X σ ω‖ ^ 2 -
        2 * (‖stoppedValue X σ ω‖ * ‖stoppedValue X τ ω‖) := by ring
  simp_rw [e]
  rw [integral_sub hts (hprod.const_mul 2), integral_add ht hs, integral_const_mul,
    integral_sub ht hs]
  linarith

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
theorem Martingale.stopIndicator_of_countable_range [OrderBot ι]
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Martingale (stopIndicator τ X) ℱ μ := by
  rw [stopIndicator_eq_indicator']
  refine (hX.stoppedProcess_of_countable_range hτ hc).indicator (fun t ↦ ℱ.mono bot_le _ ?_)
  simpa only [Set.compl_ofPred, not_le, WithTop.coe_bot] using (hτ ⊥).compl

/-- Let `τ` be a random time, under a finite measure, such that the event `{τ = ⊥}` is known at
time `⊥`, for example a stopping time. For a function `φ` which need not vanish at zero,
`stopIndicator τ (φ ∘ X)` is a martingale if and only if `φ ∘ stopIndicator τ X` is one. The two
processes differ by the constant `φ 0` on the event `{τ = ⊥}`. -/
theorem martingale_stopIndicator_comp_iff {ι Ω E G : Type*} [LinearOrder ι] [OrderBot ι]
    {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ι m}
    {τ : Ω → WithTop ι} [Zero E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {X : ι → Ω → E} (φ : E → G) (hτ : MeasurableSet[ℱ ⊥] {ω | τ ω ≤ (⊥ : ι)}) :
    Martingale (stopIndicator τ fun t ω ↦ φ (X t ω)) ℱ μ ↔
      Martingale (fun t ω ↦ φ (stopIndicator τ X t ω)) ℱ μ := by
  have hc : Martingale (fun _ : ι ↦ {ω | τ ω ≤ (⊥ : ι)}.indicator fun _ ↦ φ 0) ℱ μ :=
    (martingale_const ℱ μ (φ 0)).indicator fun t ↦ ℱ.mono bot_le _ hτ
  have he : (fun t ω ↦ φ (stopIndicator τ X t ω)) = (stopIndicator τ fun t ω ↦ φ (X t ω)) +
      fun _ : ι ↦ {ω | τ ω ≤ (⊥ : ι)}.indicator fun _ ↦ φ 0 := by
    ext t ω
    simp only [Pi.add_apply, stopIndicator_apply, indicator_apply, mem_ofPred_eq, WithTop.coe_bot,
      ← not_lt]
    split_ifs <;> simp_all
  rw [he]
  exact ⟨fun h ↦ h.add hc, fun h ↦ by simpa only [add_sub_cancel_right] using h.sub hc⟩

end MeasureTheory

namespace ProbabilityTheory.Locally

open MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [IsFiniteMeasure P] {ℱ : Filtration ι m} {X : ι → Ω → E}

/-- Countable-range stopping preserves native local martingales on a raw filtration.
The native positive-time indicator is retained, and no path regularity is required. -/
theorem martingale_stopIndicator_of_countable_range
    (hX : Locally (fun Y ↦ MeasureTheory.Martingale Y ℱ P) ℱ X P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Locally (fun Y ↦ MeasureTheory.Martingale Y ℱ P) ℱ (stopIndicator τ X) P := by
  refine locally_iff_stopIndicator.mpr
    ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hm := (hX.stopIndicator_localSeq n).stopIndicator_of_countable_range hτ hc
  simpa only [stopIndicator_stopIndicator, inf_comm] using hm

end ProbabilityTheory.Locally
