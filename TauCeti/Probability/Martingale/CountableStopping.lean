/-
Copyright (c) 2023 Rémy Degenne, 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Probability.Process.StoppedValue
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Countable-range stopping on raw filtrations

Stopping a martingale at a countable-range stopping time preserves the martingale property,
even when the time index itself is uncountable. No path regularity, completeness or right
continuity of the filtration is required. In particular this applies to discrete-grid stopping
times of continuous-time processes, as used in localization.

The filtration is only required to be σ-finite. This is enough because the σ-algebra of a
countable-range stopping time is then σ-finite too: it is glued from the σ-algebras at the values
of the time. Sampling at one bounded time needs no topology on the time index.

We first prove bounded optional sampling with conditioning at another countable-range time.
The stopped-process theorem follows by capping the stopping time at a deterministic horizon.
Sampling also preserves `Lᵖ`, and the increment of a martingale after a countable-range time is
centered when it is paired with a variable known at that time.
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
its discrete-time measurability and integrability inputs. The existing countable-range
conditional-expectation identities remain the sampling engine.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.3.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

/-- For a σ-finite filtration, the measure restricted to the σ-algebra of a stopping time with
countable range is σ-finite. The stopping time may be unbounded or take the value `⊤`. -/
theorem IsStoppingTime.sigmaFinite_stopping_time_of_countable_range {Ω ι : Type*} [PartialOrder ι]
    [Nonempty ι] {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ι m}
    [SigmaFiniteFiltration μ ℱ] {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ)
    (hc : (range τ).Countable) : SigmaFinite (μ.trim hτ.measurableSpace_le) := by
  -- cut the spanning sets at time `i` by `{τ = i}`; on `{τ = ⊤}` any time will do
  let S (v : WithTop ι) (n : ℕ) : Set Ω :=
    spanningSets (μ.trim (ℱ.le v.untopA)) n ∩ {ω | τ ω = v}
  have hS (v : WithTop ι) (n : ℕ) : MeasurableSet[ℱ v.untopA]
      (spanningSets (μ.trim (ℱ.le v.untopA)) n) := measurableSet_spanningSets _ n
  have hmeas (v : WithTop ι) (n : ℕ) : MeasurableSet[hτ.measurableSpace] (S v n) := by
    induction v using WithTop.recTopCoe with
    | top =>
      refine ⟨(le_iSup ℱ _ _ (hS ⊤ n)).inter
        (hτ.measurableSpace_le' _ (hτ.measurableSet_eq_top_of_countable_range hc)), fun i ↦ ?_⟩
      convert @MeasurableSet.empty _ (ℱ i)
      ext ω
      simp only [S, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h⟩, h'⟩
      simp [h] at h'
    | coe i =>
      exact (hτ.measurableSet_inter_eq_iff _ i).2
        ((hS i n).inter (hτ.measurableSet_eq_of_countable_range hc i))
  refine Measure.sigmaFinite_of_countable (S := ⋃ v ∈ range τ, range (S v))
    (hc.biUnion fun v _ ↦ countable_range _) ?_ ?_
  · simp only [mem_iUnion, mem_range]
    rintro _ ⟨v, -, n, rfl⟩
    rw [trim_measurableSet_eq _ (hmeas v n)]
    refine (measure_mono inter_subset_left).trans_lt ?_
    rw [← trim_measurableSet_eq (ℱ.le _) (hS v n)]
    exact measure_spanningSets_lt_top _ n
  · refine eq_univ_of_forall fun ω ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1
      ((iUnion_spanningSets (μ.trim (ℱ.le (τ ω).untopA))).symm ▸ mem_univ ω)
    exact ⟨S (τ ω) n, mem_biUnion (mem_range_self ω) (mem_range_self n), hn, rfl⟩

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [LinearOrder ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} {τ σ : Ω → WithTop ι}

section Integrability

/-- **Optional sampling at one bounded countable-range time**: the value of a martingale at a
stopping time `τ ≤ T` with countable range is the conditional expectation of its value at `T`.
Unlike Mathlib's `Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range`, this needs
no topology on the time index, and σ-finiteness is assumed of the filtration only. -/
theorem Martingale.stoppedValue_ae_eq_condExp_of_countable_range_of_le_const (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T) :
    stoppedValue X τ =ᵐ[μ] μ[X T | hτ.measurableSpace] := by
  have := hτ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hc
  have h (v : WithTop ι) (hv : v ∈ range τ) :
      ∀ᵐ ω ∂μ, τ ω = v → stoppedValue X τ ω = (μ[X T | hτ.measurableSpace]) ω := by
    obtain ⟨ω₀, rfl⟩ := hv
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω₀))
    have hiT : i ≤ T := WithTop.coe_le_coe.1 (hi ▸ hb ω₀)
    have hcond := condExp_stopping_time_ae_eq_restrict_eq_of_countable_range (μ := μ) (f := X T)
      hτ hc i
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
    (hX.stoppedValue_ae_eq_condExp_of_countable_range_of_le_const hτ hc hb).symm

/-- A martingale evaluated at a countable-range stopping time `τ ≤ T` is in `Lᵖ` as soon as its
value at `T` is, for `1 ≤ p ≤ ∞`. -/
theorem Martingale.memLp_stoppedValue_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hT : MemLp (X T) p μ) : MemLp (stoppedValue X τ) p μ :=
  (hT.condExp hp).ae_eq
    (hX.stoppedValue_ae_eq_condExp_of_countable_range_of_le_const hτ hc hb).symm

/-- Stopping a martingale at a countable-range stopping time keeps it in `Lᵖ` at every time where
it is in `Lᵖ`, for `1 ≤ p ≤ ∞`. -/
theorem Martingale.memLp_stoppedProcess_of_countable_range (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {t : ι}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : MemLp (X t) p μ) : MemLp (stoppedProcess X τ t) p μ := by
  rw [stoppedProcess_eq_stoppedValue]
  exact hX.memLp_stoppedValue_of_countable_range ((isStoppingTime_const ℱ t).min hτ)
    (((countable_singleton (t : WithTop ι)).mono range_const_subset).range_comp₂ hc min)
    (fun _ ↦ min_le_left _ _) hp ht

end Integrability

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- Once `τ ≤ σ`, the value at a bounded countable-range stopping time `τ` is already
known at `σ`. This is the restricted conditional-expectation identity, without any path
regularity assumption on the martingale. -/
theorem Martingale.condExp_stoppedValue_stopping_time_ae_eq_restrict_le_of_countable_range
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    [SigmaFinite (μ.trim hσ.measurableSpace_le)]
    (hc : (range τ).Countable) {T : ι} (hb : ∀ ω, τ ω ≤ T) :
    μ[stoppedValue X τ | hσ.measurableSpace] =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}]
      stoppedValue X τ := by
  have hint := hX.integrable_stoppedValue_of_countable_range hτ hc hb
  have hm := hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hτ hc
  have hA := hτ.measurableSet_le_stopping_time hσ
  have hB := hτ.measurableSet_stopping_time_le hσ
  rw [ae_eq_restrict_iff_indicator_ae_eq (hτ.measurableSpace_le _ hA)]
  refine (condExp_indicator hint hB).symm.trans ?_
  refine condExp_of_stronglyMeasurable hσ.measurableSpace_le ?_
    (hint.indicator (hτ.measurableSpace_le _ hA)) |>.eventuallyEq
  refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hA
    (fun t ht ↦ ?_) (hm.indicator hA) (fun ω hω ↦ Set.indicator_of_notMem hω _)
  rw [Set.inter_comm, hτ.measurableSet_inter_le_iff hσ,
    IsStoppingTime.measurableSet_min_iff hτ hσ] at ht
  simpa only [Set.inter_comm] using ht.2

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
  have := hτ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hcτ
  have := hσ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hcσ
  have := (hσ.min hτ).sigmaFinite_stopping_time_of_countable_range (μ := μ) hcmin
  have := (hτ.min hσ).sigmaFinite_stopping_time_of_countable_range (μ := μ)
    (hcτ.range_comp₂ hcσ min)
  refine (hX.stoppedValue_ae_eq_condExp_of_le_of_countable_range hτ (hσ.min hτ)
    (fun _ ↦ min_le_right _ _) hb hcτ hcmin).trans ?_
  refine ae_of_ae_restrict_of_ae_restrict_compl {ω | σ ω ≤ τ ω} ?_ ?_
  · exact condExp_min_stopping_time_ae_eq_restrict_le hσ hτ
  · have heq : μ[stoppedValue X τ | (hσ.min hτ).measurableSpace]
        =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}] μ[stoppedValue X τ | hσ.measurableSpace] := by
      have hm := hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hτ hcτ
      have hcond : μ[stoppedValue X τ | hτ.measurableSpace] = stoppedValue X τ :=
        condExp_of_stronglyMeasurable hτ.measurableSpace_le hm
          (hX.integrable_stoppedValue_of_countable_range hτ hcτ hb)
      calc
        μ[stoppedValue X τ | (hσ.min hτ).measurableSpace]
            = μ[stoppedValue X τ | (hτ.min hσ).measurableSpace] := by
                rw [hσ.measurableSpace_min hτ, hτ.measurableSpace_min hσ, inf_comm]
        _ =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}] stoppedValue X τ := by
          simpa only [hcond] using
            condExp_min_stopping_time_ae_eq_restrict_le (μ := μ) (f := stoppedValue X τ) hτ hσ
        _ =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}] μ[stoppedValue X τ | hσ.measurableSpace] := by
          exact (hX.condExp_stoppedValue_stopping_time_ae_eq_restrict_le_of_countable_range
            hτ hσ hcτ hb).symm
    rw [ae_restrict_iff' (hσ.measurableSpace_le _ (hσ.measurableSet_le_stopping_time hτ).compl)]
    rw [EventuallyEq, ae_restrict_iff'
      (hτ.measurableSpace_le _ (hτ.measurableSet_le_stopping_time hσ))] at heq
    filter_upwards [heq] with ω hω hmem
    exact hω (not_le.1 hmem).le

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
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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
