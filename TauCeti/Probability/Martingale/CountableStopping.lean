/-
Copyright (c) 2023 Rémy Degenne, 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Probability.Process.StoppedValue
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable

/-!
# Countable-range stopping on raw filtrations

Stopping a martingale at a countable-range stopping time preserves the martingale property,
even when the time index itself is uncountable. No path regularity, completeness or right
continuity of the filtration is required. In particular this applies to discrete-grid stopping
times of continuous-time processes, as used in localization.

For sampling and stopping, the filtration is only required to be σ-finite. This is enough because
the σ-algebra of a countable-range stopping time is then σ-finite too: it is glued from the
σ-algebras at the values of the time. The uniform integrability of stopped values is the exception:
it assumes a finite measure. No topology on the time index is needed, except to state results on
local martingales, and for sampling at one bounded time, or at two ordered ones, the index may even
be partially ordered.

We first prove bounded optional sampling with conditioning at another countable-range time.
The stopped-process theorem follows by capping the stopping time at a deterministic horizon.
Sampling also preserves `Lᵖ`, and the increment of a martingale after a countable-range time is
orthogonal in expectation to every variable known at that time: if their pairing is integrable, it
has mean zero, and otherwise its integral is zero by convention
(`MeasureTheory.Martingale.integral_bilin_stoppedValue_sub_min_eq_zero_of_countable_range`, and
`MeasureTheory.Martingale.integral_bilin_stoppedValue_sub_stoppedValue_eq_zero_of_countable_range`
for two ordered times on a partially ordered index).
Under a finite measure, the values of a martingale at countable-range stopping times below one
horizon are uniformly integrable, also in `Lᵖ` when the value at the horizon is in `Lᵖ`; this is
what is needed to pass to limits of such times.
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
`MeasureTheory.condExp_min_stopping_time_ae_eq_of_countable_range`. Every sampling
step goes through the identity at one bounded time,
`MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_countable_range`.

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
  [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : ι → Ω → E} {τ σ : Ω → WithTop ι}

section OneTime

variable [PartialOrder ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]

/-- **Optional sampling at one bounded countable-range time**: the value of a martingale at a
stopping time `τ ≤ T` with countable range is the conditional expectation of its value at `T`.
Unlike Mathlib's `Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range`, this needs
no topology on the time index, which may be partially ordered, and σ-finiteness is assumed of the
filtration only. -/
theorem Martingale.stoppedValue_ae_eq_condExp_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T) :
    stoppedValue X τ =ᵐ[μ] μ[X T | hτ.measurableSpace] := by
  have := hτ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hc
  have h (v : WithTop ι) (hv : v ∈ range τ) :
      ∀ᵐ ω ∂μ, τ ω = v → stoppedValue X τ ω = (μ[X T | hτ.measurableSpace]) ω := by
    obtain ⟨ω₀, rfl⟩ := hv
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω₀))
    have hiT : i ≤ T := WithTop.coe_le_coe.1 (hi ▸ hb ω₀)
    have hcond : μ[X T | hτ.measurableSpace] =ᵐ[μ.restrict {ω | τ ω = i}] μ[X T | ℱ i] :=
      condExp_ae_eq_restrict_of_measurableSpace_eq_on hτ.measurableSpace_le (ℱ.le i)
        (hτ.measurableSet_stopping_eq_of_countable_range hc i) fun t ↦ by
          rw [inter_comm _ t, hτ.measurableSet_inter_eq_iff]
    rw [EventuallyEq, ae_restrict_iff' (ℱ.le i _ (hτ.measurableSet_eq_of_countable_range hc i))]
      at hcond
    filter_upwards [hcond, hX.condExp_ae_eq hiT] with ω h₁ h₂ hω
    rw [← hi] at hω
    rw [stoppedValue_of_eq hω, h₁ hω, h₂]
  filter_upwards [(ae_ball_iff hc).2 h] with ω hω
  exact hω _ (mem_range_self ω) rfl

/-- A martingale evaluated at a bounded countable-range stopping time is integrable, even
when the time index is uncountable. -/
theorem Martingale.integrable_stoppedValue_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι}
    (hb : ∀ ω, τ ω ≤ T) : Integrable (stoppedValue X τ) μ :=
  integrable_condExp.congr
    (hX.stoppedValue_ae_eq_condExp_of_countable_range hτ hc hb).symm

/-- A martingale evaluated at a countable-range stopping time `τ ≤ T` is in `Lᵖ` as soon as its
value at `T` is, for `1 ≤ p ≤ ∞`. -/
theorem Martingale.memLp_stoppedValue_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hT : MemLp (X T) p μ) : MemLp (stoppedValue X τ) p μ :=
  (hT.condExp hp).ae_eq
    (hX.stoppedValue_ae_eq_condExp_of_countable_range hτ hc hb).symm

/-- **Optional sampling at two ordered countable-range times**: for stopping times `σ ≤ τ` with
countable range and `τ` bounded, the value of a martingale at `σ` is the conditional expectation of
its value at `τ`. Unlike Mathlib's `Martingale.stoppedValue_ae_eq_condExp_of_le_of_countable_range`,
this needs no topology on the time index, which may be partially ordered, and σ-finiteness is
assumed of the filtration only. -/
theorem Martingale.stoppedValue_ae_eq_condExp_stoppedValue_of_countable_range
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (hστ : σ ≤ τ)
    (hcτ : (range τ).Countable) (hcσ : (range σ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T) :
    stoppedValue X σ =ᵐ[μ] μ[stoppedValue X τ | hσ.measurableSpace] := by
  have := hτ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hcτ
  exact (hX.stoppedValue_ae_eq_condExp_of_countable_range hσ hcσ
    fun ω ↦ (hστ ω).trans (hb ω)).trans <|
      (condExp_condExp_of_le (hσ.measurableSpace_mono hτ hστ) hτ.measurableSpace_le).symm.trans
        (condExp_congr_ae (hX.stoppedValue_ae_eq_condExp_of_countable_range hτ hcτ hb).symm)

/-- Let `σ ≤ τ` be countable-range stopping times with `τ` bounded. The increment of a martingale
from `σ` to `τ` has mean zero when paired by a continuous bilinear map with a variable `ξ` known at
time `σ`: `∫ B ξ (X_τ - X_σ) = 0`. In the nonintegrable case or for an incomplete codomain, the
integral is zero by convention. The time index may be partially ordered. -/
theorem Martingale.integral_bilin_stoppedValue_sub_stoppedValue_eq_zero_of_countable_range
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G) (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (hστ : σ ≤ τ)
    (hcτ : (range τ).Countable) (hcσ : (range σ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T)
    {ξ : Ω → F} (hξ : AEStronglyMeasurable[hσ.measurableSpace] ξ μ) :
    ∫ ω, B (ξ ω) (stoppedValue X τ ω - stoppedValue X σ ω) ∂μ = 0 := by
  by_cases hG : CompleteSpace G
  swap
  · exact integral_of_not_completeSpace hG
  have := hσ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hcσ
  rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp B hσ.measurableSpace_le hξ
    (hX.integrable_stoppedValue_of_countable_range hτ hcτ hb)]
  refine integral_congr_ae ?_
  filter_upwards [hX.stoppedValue_ae_eq_condExp_stoppedValue_of_countable_range hτ hσ hστ hcτ hcσ
    hb] with ω h
  rw [h]

omit [SigmaFiniteFiltration μ ℱ] in
/-- The values of a martingale at countable-range stopping times bounded by a common `T` form a
uniformly `Lᵖ`-integrable family as soon as the value at `T` belongs to `Lᵖ`, for finite
`p ≥ 1`. -/
theorem Martingale.uniformIntegrable_stoppedValue_of_countable_range {κ : Type*}
    [IsFiniteMeasure μ] (hX : Martingale X ℱ μ) {ρ : κ → Ω → WithTop ι}
    (hρ : ∀ k, IsStoppingTime ℱ (ρ k)) (hc : ∀ k, (range (ρ k)).Countable) {T : ι}
    (hb : ∀ k ω, ρ k ω ≤ T) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hT : MemLp (X T) p μ) :
    UniformIntegrable (fun k ↦ stoppedValue X (ρ k)) p μ :=
  (hT.uniformIntegrable_condExp hp hp_top fun k ↦ (hρ k).measurableSpace_le).ae_eq fun k ↦
    (hX.stoppedValue_ae_eq_condExp_of_countable_range (hρ k) (hc k) (hb k)).symm

end OneTime

variable [LinearOrder ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]

/-- Stopping a martingale at a countable-range stopping time keeps it in `Lᵖ` at every time where
it is in `Lᵖ`, for `1 ≤ p ≤ ∞`. -/
theorem Martingale.memLp_stoppedProcess_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {t : ι}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : MemLp (X t) p μ) : MemLp (stoppedProcess X τ t) p μ := by
  rw [stoppedProcess_eq_stoppedValue]
  exact hX.memLp_stoppedValue_of_countable_range ((isStoppingTime_const ℱ t).min hτ)
    (((countable_singleton (t : WithTop ι)).mono range_const_subset).range_comp₂ hc min)
    (fun _ ↦ min_le_left _ _) hp ht

/-- Bounded optional sampling at two countable-range times on a possibly uncountable time
index: conditioning the value at `τ` on the information at `σ` gives the value at `σ ∧ τ`.
Only `τ` is required to be bounded, and no topology on the time index is needed. -/
theorem Martingale.stoppedValue_min_ae_eq_condExp_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hcτ : (range τ).Countable) (hcσ : (range σ).Countable) {T : ι}
    (hb : ∀ ω, τ ω ≤ T) :
    stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) =ᵐ[μ]
      μ[stoppedValue X τ | hσ.measurableSpace] := by
  have hcmin := hcσ.range_comp₂ hcτ min
  have := (hσ.min hτ).sigmaFinite_stopping_time_of_countable_range (μ := μ) hcmin
  exact (hX.stoppedValue_ae_eq_condExp_stoppedValue_of_countable_range hτ (hσ.min hτ)
    (fun _ ↦ min_le_right _ _) hcτ hcmin hb).trans <|
      condExp_min_stopping_time_ae_eq_of_countable_range hσ hτ hcσ hcτ
        (hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hτ hcτ)

/-- The increment of a martingale after a stopping time `τ`, up to a bounded stopping time `σ`, has
mean zero when paired by a continuous bilinear map with a variable `ξ` known at time `τ`:
`∫ B ξ (X_σ - X_{τ ∧ σ}) = 0`, for stopping times with countable range. In the nonintegrable case or
for an incomplete codomain, the integral is zero by convention. -/
theorem Martingale.integral_bilin_stoppedValue_sub_min_eq_zero_of_countable_range
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G) (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hcτ : (range τ).Countable) (hcσ : (range σ).Countable) {T : ι} (hb : ∀ ω, σ ω ≤ T)
    {ξ : Ω → F} (hξ : AEStronglyMeasurable[hτ.measurableSpace] ξ μ) :
    ∫ ω, B (ξ ω) (stoppedValue X σ ω - stoppedValue X (fun ω ↦ min (τ ω) (σ ω)) ω) ∂μ = 0 := by
  by_cases hG : CompleteSpace G
  swap
  · exact integral_of_not_completeSpace hG
  have := hτ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hcτ
  rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp B hτ.measurableSpace_le hξ
    (hX.integrable_stoppedValue_of_countable_range hσ hcσ hb)]
  refine integral_congr_ae ?_
  filter_upwards [hX.stoppedValue_min_ae_eq_condExp_of_countable_range hσ hτ hcσ hcτ hb] with ω h
  rw [h]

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

end MeasureTheory

namespace ProbabilityTheory.Locally

open MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ] {X : ι → Ω → E}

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
