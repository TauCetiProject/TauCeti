/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.Projection.Predictable
import TauCeti.Algebra.Notation.Indicator
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Probability.Martingale.PredictableTime
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The predictable projection of a martingale

Let `M` be a càdlàg martingale with values in a Banach space, for a finite measure. The value of `M`
at a predictable time `τ` is best predicted, just before `τ`, by its left value `M_{τ−}`. In terms
of projections: for every time `t`, the predictable projection of `M 1_{[⊥, t]}` is `M₋ 1_{[⊥, t]}`,
where `M₋` is the left-limit process (`MeasureTheory.leftLimProcess`). The predictable projection of
`M` itself is `M₋` if the variables `M_τ 1_{τ < ∞}` are integrable at the predictable times `τ`,
and in particular if time has a largest element. The process `M 1_{[⊥, t]}` is optional and its
values at the stopping times are integrable, so it is its own optional projection. Hence the two
projections of `M 1_{[⊥, t]}` differ by the jumps of `M` on `[⊥, t]`.

If `M` is predictable, then `M 1_{[⊥, t]}` is its own predictable projection, for every time `t`. By
uniqueness of the projection, `M = M₋` on every interval `[⊥, t]`, hence at all times, up to
indistinguishability: a predictable càdlàg martingale has no jumps. This is why the martingale part
of a decomposition into a martingale and a predictable process is unique up to a martingale without
jumps. The restriction to `[⊥, t]` matters: the variables `M_τ 1_{τ < ∞}` need not be integrable,
and `M` itself need not be its own projection.

The filtration is arbitrary: it need be neither right-continuous nor complete. Time is a
conditionally complete linear order with a least element and a second-countable order topology. It
may have gaps, in which case the jump at a time with an immediate predecessor is the increment from
that predecessor.

## Main results

* `MeasureTheory.Martingale.isPredictableProjection_indicator_Iic`: the predictable projection of
  `M 1_{[⊥, t]}` is `M₋ 1_{[⊥, t]}`.
* `MeasureTheory.Martingale.isPredictableProjection_leftLimProcess`: the predictable projection of
  `M` is `M₋`, if `M_τ 1_{τ < ∞}` is integrable for every predictable time `τ`.
* `MeasureTheory.Martingale.indist_leftLimProcess_of_isStronglyPredictable`,
  `MeasureTheory.Martingale.ae_hasNoJumps_of_isStronglyPredictable`: a predictable martingale with
  almost surely càdlàg paths has no jumps.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 13.7 and 14.5.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter V.

## Provenance

The statements `isPredictableProjection_indicator_Iic` and `ae_hasNoJumps_of_isStronglyPredictable`
are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/GeneralTheory/PredictableProjection.lean` and
`BrownianMotion/GeneralTheory/MartingalePredictable.lean` by Rémy Degenne. They are proved there
under the usual conditions, and the absence of jumps through an exhaustion of the jumps by
predictable times.
-/

public section

open Filter Function ProbabilityTheory Set
open scoped Topology

namespace MeasureTheory.Martingale

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {𝓕 : Filtration ι mΩ} {M : ι → Ω → E}

/-- The values at the predictable times of a càdlàg martingale restricted to `[⊥, t]` are
integrable. -/
private theorem integrable_indicator_stoppedValue_indicator_Iic (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsCadlag (M · ω)) (t : ι) {τ : Ω → WithTop ι} (hτ : IsPredictableTime 𝓕 τ) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue ((Iic t).indicator M) τ)) P := by
  rw [indicator_stoppedValue_indicator_Iic]
  exact hM.integrable_indicator_stoppedValue (.of_forall fun ω ↦ (hc ω).isRightContinuous)
    hτ.isStoppingTime t

/-- **The predictable projection of a martingale is its left-limit process** (Métivier 14.5), on
every interval `[⊥, t]`: if `M` is a càdlàg martingale, then `M₋ 1_{[⊥, t]}` is a predictable
projection of `M 1_{[⊥, t]}`. -/
theorem isPredictableProjection_indicator_Iic (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsCadlag (M · ω)) (t : ι) :
    IsPredictableProjection 𝓕 P ((Iic t).indicator M) ((Iic t).indicator (leftLimProcess M)) := by
  borelize ι
  refine ⟨(hM.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
    hc).indicator_of_measurableSet measurableSet_Iic, fun τ hτ ↦ ?_⟩
  rw [indicator_stoppedValue_indicator_Iic, indicator_stoppedValue_indicator_Iic]
  exact (hM.condExp_indicator_stoppedValue_ae_eq_leftLimProcess_of_isPredictableTime hc hτ t).symm

/-- **The predictable projection of a càdlàg martingale is its left-limit process**, if the
variables `M_τ 1_{τ < ∞}` are integrable at the predictable times `τ`. This holds for instance if
`M` is closed by an integrable variable. See
`MeasureTheory.Martingale.isPredictableProjection_indicator_Iic` for the version on `[⊥, t]`, which
needs no additional integrability of the values at random times. -/
theorem isPredictableProjection_leftLimProcess (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsCadlag (M · ω)) (hint : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ)) P) :
    IsPredictableProjection 𝓕 P M (leftLimProcess M) := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
  -- every process is the pointwise limit of its restrictions to the intervals `[⊥, u n]`
  have hlim (Y : ι → Ω → E) (s : ι) (ω : Ω) :
      Tendsto (fun n ↦ (Iic (u n)).indicator Y s ω) atTop (𝓝 (Y s ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually_ge_atTop s] with n hn
    rw [indicator_of_mem (mem_Iic.2 hn)]
  convert IsProjection.limUnder (Z := M)
    (fun n ↦ hM.isPredictableProjection_indicator_Iic hc (u n))
    (fun n τ hτ ↦ (hM.integrable_indicator_stoppedValue_indicator_Iic hc _ hτ).aestronglyMeasurable)
    (fun τ hτ ↦ ⟨_, (hint τ hτ).norm, fun n ↦ .of_forall fun ω ↦ ?_⟩)
    (fun τ _ ↦ .of_forall fun ω ↦ ?_) using 1
  · ext s ω
    exact (hlim _ s ω).limUnder_eq.symm
  · by_cases h : τ ω = ⊤
    · simp [h]
    · by_cases h' : (τ ω).untopA ≤ u n <;> simp [h, h', stoppedValue]
  · by_cases h : τ ω = ⊤
    · simp [h]
    · simpa [h, stoppedValue] using hlim M _ ω

/-- If time has a largest element, the predictable projection of a càdlàg martingale is its
left-limit process. -/
theorem isPredictableProjection_leftLimProcess_of_orderTop [OrderTop ι] (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsCadlag (M · ω)) : IsPredictableProjection 𝓕 P M (leftLimProcess M) := by
  simpa using hM.isPredictableProjection_indicator_Iic hc ⊤

/-- The case of `MeasureTheory.Martingale.indist_leftLimProcess_of_isStronglyPredictable` where
every path is càdlàg. -/
private theorem indist_leftLimProcess_of_forall_isCadlag (hM : Martingale M 𝓕 P)
    (hpred : IsStronglyPredictable 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) :
    M ≡ᵐ[P] leftLimProcess M := by
  borelize ι
  -- on `[⊥, t]`, both processes are predictable projections of `M 1_{[⊥, t]}`
  have key (t : ι) : (Iic t).indicator M ≡ᵐ[P] (Iic t).indicator (leftLimProcess M) :=
    IsPredictableProjection.indist
      ((ProjectionSetting.isCompatible_predictable 𝓕).isProjection_self (fun _ _ ↦ inferInstance)
        (hpred.indicator_of_measurableSet measurableSet_Iic)
        fun _ hτ ↦ hM.integrable_indicator_stoppedValue_indicator_Iic hc t hτ)
      (hM.isPredictableProjection_indicator_Iic hc t)
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
  filter_upwards [ae_all_iff.2 fun n ↦ key (u n)] with ω hω s
  obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop s).exists
  simpa only [indicator_of_mem (mem_Iic.2 hn)] using hω n s

/-- A predictable martingale with almost surely càdlàg paths is indistinguishable from its
left-limit process. -/
theorem indist_leftLimProcess_of_isStronglyPredictable (hM : Martingale M 𝓕 P)
    (hpred : IsStronglyPredictable 𝓕 M) (hc : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    M ≡ᵐ[P] leftLimProcess M := by
  obtain ⟨N, hbad, -, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  -- once the null sets are adjoined to the filtration, the paths on `N` can be set to zero
  have hN' := 𝓕.measurableSet_nullAugment_of_null P ⊥ hN
  have hpred' : IsStronglyPredictable (𝓕.nullAugment P) fun t ↦ Nᶜ.indicator (M t) := by
    have hle : 𝓕.predictable ≤ (𝓕.nullAugment P).predictable :=
      measurableSpace_le_predictable_of_measurableSet
        (fun A hA ↦ measurableSet_predictable_singleton_bot_prod (𝓕.le_nullAugment P ⊥ A hA))
        fun i A hA ↦ measurableSet_predictable_Ioi_prod (𝓕.le_nullAugment P i A hA)
    have h := (StronglyMeasurable.mono hpred hle).indicator
      (measurableSet_predictable_univ_prod hN'.compl)
    rwa [univ_prod, ← uncurry_indicator] at h
  have hc' (ω : Ω) : IsCadlag fun t ↦ Nᶜ.indicator (M t) ω := by
    by_cases hω : ω ∈ N
    · simp [hω, (continuous_const (y := (0 : E))).isCadlag]
    · simpa [hω] using by_contra fun h ↦ hω (hbad h)
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  have hM' : @Martingale (NullMeasurableSpace Ω P) E ι _ _ _ _
      (fun t ↦ Nᶜ.indicator (M t)) (𝓕.nullAugment P) P.completion := by
    refine hM.nullAugment.congr (fun t ↦ ((hM.stronglyMeasurable t).mono
      (𝓕.le_nullAugment P t)).indicator (𝓕.measurableSet_nullAugment_of_null P t hN).compl)
      fun t ↦ Filter.EventuallyEq.filter_mono ?_ P.ae_completion.le
    filter_upwards [hNae] with ω hω
    exact (indicator_of_mem (mem_compl hω) (M t)).symm
  -- instance search does not identify `NullMeasurableSpace Ω P` with `Ω`, so state the instance
  have : @IsFiniteMeasure (NullMeasurableSpace Ω P) (@eventuallyMeasurableSpace Ω mΩ (ae P) _)
      P.completion :=
    Measure.completion.isFiniteMeasure P
  have key : ∀ᵐ ω ∂P, ∀ t, Nᶜ.indicator (M t) ω =
      leftLimProcess (fun t ↦ Nᶜ.indicator (M t)) t ω :=
    P.ae_completion ▸ hM'.indist_leftLimProcess_of_forall_isCadlag hpred' hc'
  filter_upwards [key, hNae] with ω h hω t
  have hpath (s : ι) : Nᶜ.indicator (M s) ω = M s ω := indicator_of_mem (mem_compl hω) (M s)
  exact (hpath t).symm.trans ((h t).trans (leftLimProcess_congr fun s _ ↦ hpath s))

/-- **A predictable càdlàg martingale has no jumps** (Métivier 13.7): if a predictable martingale
has almost surely càdlàg paths, then almost every path is continuous and takes the same value at `s`
and `t` whenever `t` covers `s`. -/
theorem ae_hasNoJumps_of_isStronglyPredictable (hM : Martingale M 𝓕 P)
    (hpred : IsStronglyPredictable 𝓕 M) (hc : ∀ᵐ ω ∂P, IsCadlag (M · ω)) :
    ∀ᵐ ω ∂P, TauCeti.HasNoJumps (M · ω) := by
  filter_upwards [hM.indist_leftLimProcess_of_isStronglyPredictable hpred hc, hc] with ω hω hcω
  exact hcω.hasNoJumps_iff_leftLimProcess_eq.2 hω

end MeasureTheory.Martingale
