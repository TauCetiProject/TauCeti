/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Foretellable.Basic
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.SingleJump.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Completion
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Probability.Martingale.RightContinuousFiltration
import TauCeti.Probability.Martingale.SingleJump
import TauCeti.Probability.Process.AEStronglyAdapted
import TauCeti.Probability.Process.Filtration.Completion
import TauCeti.Probability.Process.Foretellable.Predictable
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Martingales at foretellable times

Let `M` be a martingale with values in a Banach space, with right-continuous paths with left limits,
and let `τ` be a foretellable time (`TauCeti.IsForetellable`): a stopping time which is almost
surely announced by stopping times `σ n`, in the sense of `TauCeti.Announces`. The left value of `M`
at `τ` is then the best prediction of `M` from the strict past `𝓕_{τ−}`: for every time `t`,

`M_{τ−} 1_{τ ≤ t} = E[M_t 1_{τ ≤ t} | 𝓕_{τ−}]`

(`MeasureTheory.Martingale.indicator_stoppedValue_leftLimProcess_ae_eq_condExp`). Hence a martingale
does not jump in conditional mean at a foretellable time: `E[(M_τ - M_{τ−}) 1_{τ ≤ t} | 𝓕_{τ−}] = 0`
for every `t`, and the same holds on `{τ < ∞}` as soon as the jump there is integrable
(`MeasureTheory.Martingale.condExp_indicator_sub_leftLimProcess_ae_eq_zero`). The time `τ` need not
be bounded, and the filtration is neither complete nor right-continuous.

The left value has the same description at a predictable time, for a martingale with almost surely
càdlàg paths on a conditionally complete time index. Again the filtration is arbitrary: once the
null sets are adjoined to it, `M` has a version with càdlàg paths everywhere, and a predictable time
is foretellable for the right-continuous hull of the filtration.

The time index is any linear order with a least element and a second-countable order topology. It
may have gaps, as `ℕ` does. The left value `M_{τ−}` is the value at `τ` of the left-limit process
`MeasureTheory.leftLimProcess M`: at a time `s` it is the value at the predecessor of `s` when there
is one, and the left limit of the path otherwise. At the initial time, it is the value itself.

## Main statements

* `MeasureTheory.IsStoppingTime.ae_tendsto_condExp_leftMeasurableSpace`: along an increasing
  announcing sequence `σ n` of `τ`, `E[f | 𝓕_{σ n}]` converges almost surely to `E[f | 𝓕_{τ−}]`.
* `MeasureTheory.Martingale.indicator_stoppedValue_leftLimProcess_ae_eq_condExp`: the left value of
  a martingale at a foretellable time.
* `MeasureTheory.Martingale.condExp_indicator_stoppedValue_ae_eq_leftLimProcess`:
  `E[M_τ 1_{τ ≤ t} | 𝓕_{τ−}] = M_{τ−} 1_{τ ≤ t}`.
* `MeasureTheory.Martingale.condExp_indicator_Iic_sub_leftLimProcess_ae_eq_zero` and
  `MeasureTheory.Martingale.condExp_indicator_sub_leftLimProcess_ae_eq_zero`: the jump at a
  foretellable time has zero conditional mean, on `{τ ≤ t}` and on `{τ < ∞}`.
* `MeasureTheory.Martingale.martingale_singleJump_sub_leftLimProcess`: the process whose only jump
  is that of a martingale at a foretellable time is a martingale.
* `MeasureTheory.Martingale.ae_stoppedValue_eq_leftLimProcess_of_isStronglyPredictable`: a
  predictable martingale does not jump at a foretellable time.
* `Martingale.indicator_stoppedValue_leftLimProcess_ae_eq_condExp_of_isPredictableTime` and
  `Martingale.condExp_indicator_stoppedValue_ae_eq_leftLimProcess_of_isPredictableTime`, in the
  namespace `MeasureTheory`: the left value of a martingale with almost surely càdlàg paths at a
  predictable time, for an arbitrary filtration.
* `Martingale.integrable_indicator_stoppedValue_leftLimProcess_of_isPredictableTime` and
  `Martingale.integral_indicator_stoppedValue_leftLimProcess_of_isPredictableTime`, in the
  namespace `MeasureTheory`: this left value is integrable on `{τ ≤ t}`, with the expectation of
  `M_t 1_{τ ≤ t}`.
* `MeasureTheory.Martingale.indicator_leftLim_ae_eq_condExp` and
  `MeasureTheory.Martingale.condExp_indicator_sub_leftLim_ae_eq_zero`: the case of the time index
  `ℝ≥0`, with Mathlib's `Function.leftLim`.
* `MeasureTheory.Martingale.indicator_pred_ae_eq_condExp` and
  `MeasureTheory.Martingale.condExp_indicator_sub_pred_ae_eq_zero`: on `ℕ`, every predictable time
  is foretellable, so `M_{τ-1} 1_{τ ≤ t} = E[M_t 1_{τ ≤ t} | 𝓕_{τ−}]`, and the increment
  `(M_τ - M_{τ-1}) 1_{τ < ∞}` has zero conditional mean if it is integrable.

## Implementation notes

The strict past of `τ` agrees up to null sets with the σ-algebra generated by the pasts of the
announcing times `σ n`
(`MeasureTheory.IsStoppingTime.leftMeasurableSpace_le_eventuallyMeasurableSpace_iSup` and its
converse). The main theorem is Lévy's upward theorem applied to the identities
`M_{σ n} = E[M_t | 𝓕_{σ n}]` of optional sampling, which hold on `{σ n ≤ t}`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 13.6 and 13.7.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapters II–IV.

## Provenance

The statements `indicator_stoppedValue_leftLimProcess_ae_eq_condExp`,
`condExp_indicator_sub_leftLimProcess_ae_eq_zero` and
`ae_stoppedValue_eq_leftLimProcess_of_isStronglyPredictable`, and the use of optional sampling and
Lévy's theorem in their proofs, are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/MartingalePredictable.lean` by Rémy Degenne, declarations
`Martingale.indicator_stoppedValue_leftLimProcess_ae_eq_condExp`,
`Martingale.condExp_indicator_stoppedValue_jump` and `Martingale.ae_forall_jump_eq_zero`.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace MeasureTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {σ : ℕ → Ω → WithTop ι}
  {τ : Ω → WithTop ι} [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [NormedAddCommGroup E]

/-- **Lévy's upward theorem along an announcing sequence.** If the increasing stopping times `σ n`
announce the stopping time `τ` almost surely, then the conditional expectations given the pasts of
the `σ n` converge almost surely to the conditional expectation given the strict past of `τ`. By
`TauCeti.IsForetellable.exists_monotone`, a foretellable time has such a sequence. The measure need
only be σ-finite on the filtration. -/
theorem IsStoppingTime.ae_tendsto_condExp_leftMeasurableSpace [SigmaFiniteFiltration μ 𝓕]
    [NormedSpace ℝ E] [CompleteSpace E] (hτ : IsStoppingTime 𝓕 τ)
    (hσ : ∀ n, IsStoppingTime 𝓕 (σ n)) (hmono : ∀ ω, Monotone (σ · ω))
    (h : ∀ᵐ ω ∂μ, TauCeti.Announces (σ · ω) (τ ω)) (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[f | (hσ n).measurableSpace] ω) atTop
      (𝓝 (μ[f | 𝓕.leftMeasurableSpace τ] ω)) := by
  let 𝒢 : Filtration ℕ mΩ := ⟨fun n ↦ (hσ n).measurableSpace,
    fun _ _ h ↦ (hσ _).measurableSpace_mono (hσ _) (hmono · h),
    fun n ↦ (hσ n).measurableSpace_le⟩
  have : SigmaFiniteFiltration μ 𝒢 := ⟨fun n ↦ sigmaFinite_stopping_time (hσ n)⟩
  -- The strict past of `τ` agrees with the σ-algebra generated by the pasts up to null sets.
  have heq : μ[f | 𝓕.leftMeasurableSpace τ] =ᵐ[μ] μ[f | ⨆ n, 𝒢 n] :=
    TauCeti.MeasureTheory.condExp_ae_eq_condExp_of_forall_exists_ae_eq
      hτ.leftMeasurableSpace_le_ambient (iSup_le 𝒢.le)
      (hτ.leftMeasurableSpace_le_eventuallyMeasurableSpace_iSup hσ h)
      (hτ.iSup_measurableSpace_le_eventuallyMeasurableSpace_leftMeasurableSpace hσ h)
  filter_upwards [heq, tendsto_ae_condExp_iSup (ℱ := 𝒢) f] with ω h1 h2
  exact h1 ▸ h2

variable [MeasurableSpace ι] [BorelSpace ι] {M : ι → Ω → E}

namespace Martingale

variable [IsFiniteMeasure μ] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Left value of a martingale at a foretellable time** (Métivier 13.6). Let `M` be a strongly
progressive martingale with almost surely càdlàg paths, and `τ` a foretellable time. For every
time `t`, `M_{τ−} 1_{τ ≤ t} = E[M_t 1_{τ ≤ t} | 𝓕_{τ−}]` almost surely. -/
theorem indicator_stoppedValue_leftLimProcess_ae_eq_condExp (hM : Martingale M 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 M) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω))
    (hτ : TauCeti.IsForetellable 𝓕 τ μ) (t : ι) :
    {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) =ᵐ[μ]
      μ[{ω | τ ω ≤ t}.indicator (M t) | 𝓕.leftMeasurableSpace τ] := by
  obtain ⟨σ, hσ, hmono, hle, hann⟩ := hτ.exists_monotone
  -- Optional sampling at the times `t` and `σ n`, on the event `{σ n ≤ t}`.
  have hsamp (n : ℕ) : ∀ᵐ ω ∂μ, σ n ω ≤ t →
      stoppedValue M (σ n) ω = μ[M t | (hσ n).measurableSpace] ω := by
    filter_upwards [hM.stoppedValue_min_ae_eq_condExp' hprog (hc.mono fun _ h ↦ h.isRightContinuous)
      (isStoppingTime_const 𝓕 t) (hσ n) (fun _ ↦ le_rfl)] with ω h1 h
    rw [stoppedValue_const] at h1
    rw [← h1]
    simp only [stoppedValue, min_eq_right h]
  refine EventuallyEq.trans ?_ (condExp_indicator (hM.integrable t)
    (𝓕.measurable_leftMeasurableSpace τ measurableSet_Iic)).symm
  filter_upwards [hc, hann, ae_all_iff.2 hsamp,
    hτ.isStoppingTime.ae_tendsto_condExp_leftMeasurableSpace hσ hmono hann (M t)]
    with ω hcω hω' h1 h2
  by_cases hω : τ ω ≤ t
  · rw [indicator_of_mem (s := {ω | τ ω ≤ t}) hω, indicator_of_mem (s := τ ⁻¹' Iic ↑t) hω]
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hω.trans_lt (WithTop.coe_lt_top t)).ne
    exact tendsto_nhds_unique
      (tendsto_stoppedValue_leftLimProcess hω' hs.symm (hcω.tendsto_nhdsLT s))
      (h2.congr fun n ↦ (h1 n ((hle n ω).trans hω)).symm)
  · rw [indicator_of_notMem (s := {ω | τ ω ≤ t}) hω, indicator_of_notMem (s := τ ⁻¹' Iic ↑t) hω]

/-- The left value of a martingale at a foretellable time `τ` is integrable on `{τ ≤ t}`. -/
theorem integrable_indicator_stoppedValue_leftLimProcess (hM : Martingale M 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 M) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω))
    (hτ : TauCeti.IsForetellable 𝓕 τ μ) (t : ι) :
    Integrable ({ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ)) μ :=
  integrable_condExp.congr
    (hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp hprog hc hτ t).symm

/-- At a foretellable time `τ`, the conditional expectation of the value of a martingale given the
strict past of `τ` is its left value: `E[M_τ 1_{τ ≤ t} | 𝓕_{τ−}] = M_{τ−} 1_{τ ≤ t}` for every
time `t`. -/
theorem condExp_indicator_stoppedValue_ae_eq_leftLimProcess (hM : Martingale M 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 M) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω))
    (hτ : TauCeti.IsForetellable 𝓕 τ μ) (t : ι) :
    μ[{ω | τ ω ≤ t}.indicator (stoppedValue M τ) | 𝓕.leftMeasurableSpace τ] =ᵐ[μ]
      {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) := by
  have hm := hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  have hcont := hc.mono fun _ h ↦ h.isRightContinuous
  have hint := hM.integrable_indicator_stoppedValue hcont hτ.isStoppingTime t
  refine EventuallyEq.trans ?_
    (hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp hprog hc hτ t).symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm
    ((hM.integrable t).indicator (𝓕.le t _ (hτ.isStoppingTime.measurableSet_le t)))
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hm hint hA]
  exact hM.setIntegral_indicator_stoppedValue_eq hcont hτ.isStoppingTime t
    (hτ.isStoppingTime.leftMeasurableSpace_le _ hA)

/-- **A martingale does not jump in conditional mean at a foretellable time**, on the event
`{τ ≤ t}`: `E[(M_τ - M_{τ−}) 1_{τ ≤ t} | 𝓕_{τ−}] = 0` for every time `t`. -/
theorem condExp_indicator_Iic_sub_leftLimProcess_ae_eq_zero (hM : Martingale M 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 M) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω))
    (hτ : TauCeti.IsForetellable 𝓕 τ μ) (t : ι) :
    μ[{ω | τ ω ≤ t}.indicator (stoppedValue M τ - stoppedValue (leftLimProcess M) τ) |
      𝓕.leftMeasurableSpace τ] =ᵐ[μ] 0 := by
  have hval := hM.condExp_indicator_stoppedValue_ae_eq_leftLimProcess hprog hc hτ t
  have hint := hM.integrable_indicator_stoppedValue_leftLimProcess hprog hc hτ t
  have hself := condExp_of_aestronglyMeasurable' hτ.isStoppingTime.leftMeasurableSpace_le_ambient
    (stronglyMeasurable_condExp.aestronglyMeasurable.congr hval) hint
  rw [indicator_sub']
  filter_upwards [condExp_sub (hM.integrable_indicator_stoppedValue
    (hc.mono fun _ h ↦ h.isRightContinuous) hτ.isStoppingTime t) hint
      (𝓕.leftMeasurableSpace τ), hval, hself]
    with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]

/-- **A martingale does not jump in conditional mean at a foretellable time.** If the jump
`(M_τ - M_{τ−}) 1_{τ < ∞}` of the martingale `M` at the foretellable time `τ` is integrable, then
its conditional expectation given the strict past of `τ` is zero. See
`MeasureTheory.Martingale.condExp_indicator_Iic_sub_leftLimProcess_ae_eq_zero` for the version on
`{τ ≤ t}`, where no integrability is assumed. -/
theorem condExp_indicator_sub_leftLimProcess_ae_eq_zero (hM : Martingale M 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 M) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω))
    (hτ : TauCeti.IsForetellable 𝓕 τ μ)
    (hint : Integrable ({ω | τ ω < ⊤}.indicator
      (stoppedValue M τ - stoppedValue (leftLimProcess M) τ)) μ) :
    μ[{ω | τ ω < ⊤}.indicator (stoppedValue M τ - stoppedValue (leftLimProcess M) τ) |
      𝓕.leftMeasurableSpace τ] =ᵐ[μ] 0 := by
  set J := {ω | τ ω < ⊤}.indicator (stoppedValue M τ - stoppedValue (leftLimProcess M) τ) with hJ
  have hzero (t : ι) : ∀ᵐ ω ∂μ, τ ω ≤ t → μ[J | 𝓕.leftMeasurableSpace τ] ω = 0 := by
    have hsub : {ω | τ ω ≤ t} ⊆ {ω | τ ω < ⊤} := fun ω hω ↦
      lt_of_le_of_lt hω (WithTop.coe_lt_top t)
    have hJt : {ω | τ ω ≤ t}.indicator J =
        {ω | τ ω ≤ t}.indicator (stoppedValue M τ - stoppedValue (leftLimProcess M) τ) := by
      rw [hJ, indicator_indicator, inter_eq_left.2 hsub]
    have h1 : μ[{ω | τ ω ≤ t}.indicator J | 𝓕.leftMeasurableSpace τ] =ᵐ[μ]
        {ω | τ ω ≤ t}.indicator (μ[J | 𝓕.leftMeasurableSpace τ]) :=
      condExp_indicator hint (𝓕.measurable_leftMeasurableSpace τ measurableSet_Iic)
    rw [hJt] at h1
    filter_upwards [h1, hM.condExp_indicator_Iic_sub_leftLimProcess_ae_eq_zero hprog hc hτ t]
      with ω h1 h2 hω
    rwa [h2, indicator_of_mem (s := {ω | τ ω ≤ t}) hω, eq_comm] at h1
  have htop : μ[{ω | τ ω = ⊤}.indicator J | 𝓕.leftMeasurableSpace τ] =ᵐ[μ]
      {ω | τ ω = ⊤}.indicator (μ[J | 𝓕.leftMeasurableSpace τ]) :=
    condExp_indicator hint (𝓕.measurableSet_leftMeasurableSpace_eq_top τ)
  have hJ0 : {ω | τ ω = ⊤}.indicator J = 0 := by
    rw [hJ, indicator_indicator]
    exact indicator_eq_zero'.2 (disjoint_left.2 fun ω _ h ↦ (h.2 : τ ω < ⊤).ne h.1)
  rw [hJ0, condExp_zero] at htop
  filter_upwards [ae_imp_of_forall_ae_le_imp hzero, htop] with ω h1 h2
  by_cases hω : τ ω = ⊤
  · exact (h2.trans (indicator_of_mem (s := {ω | τ ω = ⊤}) hω _)).symm
  · exact h1 (lt_top_iff_ne_top.2 hω)

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The process whose only jump is that of the càdlàg martingale `M` at a foretellable time `τ`,
namely `(M_τ - M_{τ−}) 1_{[[τ, ∞[[}`, is a martingale if this jump is integrable. -/
theorem martingale_singleJump_sub_leftLimProcess (hM : Martingale M 𝓕 μ)
    (hc : ∀ ω, IsCadlag (M · ω)) (hτ : TauCeti.IsForetellable 𝓕 τ μ)
    (hint : Integrable ({ω | τ ω < ⊤}.indicator
      (stoppedValue M τ - stoppedValue (leftLimProcess M) τ)) μ) :
    Martingale (singleJump τ (stoppedValue M τ - stoppedValue (leftLimProcess M) τ)) 𝓕 μ := by
  borelize ι
  have hprog := hM.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hc ω).isRightContinuous
  have hleft := (hM.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
    hc).stronglyMeasurable_indicator_stoppedValue_left τ
  simp only [← lt_top_iff_ne_top] at hleft
  rw [← singleJump_indicator_lt_top]
  refine martingale_singleJump_of_condExp_eq_zero hτ.isStoppingTime.leftMeasurableSpace_le_ambient
    hτ.isStoppingTime ?_ ?_
    (fun s A hA ↦ Filtration.measurableSet_leftMeasurableSpace_inter_const_lt hA) ?_
  · rw [indicator_sub']
    exact ((hprog.stronglyMeasurable_stoppedValue hτ.isStoppingTime).indicator
      hτ.isStoppingTime.measurableSet_lt_top).sub
      (hleft.mono hτ.isStoppingTime.leftMeasurableSpace_le)
  · simpa only [indicator_indicator, inter_self] using hint
  · simpa only [indicator_indicator, inter_self] using
      hM.condExp_indicator_sub_leftLimProcess_ae_eq_zero hprog (.of_forall hc) hτ hint

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **A predictable martingale does not jump at a foretellable time** (compare Métivier 13.7):
almost surely, its value at the foretellable time `τ` is its left value, where `τ` is finite. -/
theorem ae_stoppedValue_eq_leftLimProcess_of_isStronglyPredictable (hM : Martingale M 𝓕 μ)
    (hpred : IsStronglyPredictable 𝓕 M) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω))
    (hτ : TauCeti.IsForetellable 𝓕 τ μ) :
    ∀ᵐ ω ∂μ, τ ω < ⊤ → stoppedValue M τ ω = stoppedValue (leftLimProcess M) τ ω := by
  borelize ι
  have hprog := hpred.isStronglyProgressive
  refine ae_imp_of_forall_ae_le_imp fun t ↦ ?_
  -- On `{τ ≤ t}` the value of `M` at `τ` is known strictly before `τ`.
  have hmeas := hpred.stronglyMeasurable_indicator_Iic_stoppedValue_left τ t
  have := hM.condExp_indicator_stoppedValue_ae_eq_leftLimProcess hprog hc hτ t
  rw [condExp_of_stronglyMeasurable hτ.isStoppingTime.leftMeasurableSpace_le_ambient hmeas
    (hM.integrable_indicator_stoppedValue (hc.mono fun _ h ↦ h.isRightContinuous)
      hτ.isStoppingTime t)] at this
  filter_upwards [this] with ω hω h
  simpa only [indicator_of_mem (s := {ω | τ ω ≤ t}) h] using hω

end Martingale

end LinearOrder

/-! ### Predictable times -/

section PredictableTime

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ] {M : ι → Ω → E}

/-- Let `M` be a càdlàg martingale and `τ` a predictable time. To prove that the left value
`M_{τ−} 1_{τ ≤ t}` is the conditional expectation of `f` given the strict past of `τ`, one may pass
to the right-continuous hull of the filtration: `M` is a strongly progressive martingale for the
hull, and `τ` is foretellable for it. -/
private theorem Martingale.condExp_leftMeasurableSpace_ae_eq_of_rightCont [MeasurableSpace ι]
    [BorelSpace ι] (hM : Martingale M 𝓕 μ)
    (hc : ∀ ω, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ) (t : ι) {f : Ω → E}
    (h : Martingale M 𝓕.rightCont μ → IsStronglyProgressive 𝓕.rightCont M →
      TauCeti.IsForetellable 𝓕.rightCont τ μ →
      μ[f | 𝓕.rightCont.leftMeasurableSpace τ] =ᵐ[μ]
        {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ)) :
    μ[f | 𝓕.leftMeasurableSpace τ] =ᵐ[μ]
      {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) := by
  have hM' := hM.rightCont fun s ↦ .of_forall fun ω ↦ (hc ω).isRightContinuous s
  have hτ' := hτ.mono_filtration 𝓕.le_rightCont
  have heq := h hM' (hM'.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hc ω).isRightContinuous) hτ'.isForetellable
  -- descend to the strict past for `𝓕`, for which the left value is already measurable
  have hle := 𝓕.leftMeasurableSpace_mono_filtration 𝓕.le_rightCont τ
  have hle' := hτ'.isStoppingTime.leftMeasurableSpace_le_ambient
  have hmeas := (hM.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
    hc).stronglyMeasurable_indicator_Iic_stoppedValue_left τ t
  refine (condExp_condExp_of_le hle hle').symm.trans ((condExp_congr_ae heq).trans ?_)
  rw [condExp_of_stronglyMeasurable (hle.trans hle') hmeas (integrable_condExp.congr heq)]

namespace Martingale

/-- The case of
`MeasureTheory.Martingale.indicator_stoppedValue_leftLimProcess_ae_eq_condExp_of_isPredictableTime`
where every path is càdlàg. -/
private theorem indicator_leftLimProcess_ae_eq_condExp_of_forall_isCadlag
    (hM : Martingale M 𝓕 μ) (hc : ∀ ω, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ) (t : ι) :
    {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) =ᵐ[μ]
      μ[{ω | τ ω ≤ t}.indicator (M t) | 𝓕.leftMeasurableSpace τ] := by
  borelize ι
  exact (hM.condExp_leftMeasurableSpace_ae_eq_of_rightCont hc hτ t fun hM' hprog hτ' ↦
    (hM'.indicator_stoppedValue_leftLimProcess_ae_eq_condExp hprog (.of_forall hc) hτ' t).symm).symm

/-- The case of
`MeasureTheory.Martingale.condExp_indicator_stoppedValue_ae_eq_leftLimProcess_of_isPredictableTime`
where every path is càdlàg. -/
private theorem condExp_indicator_ae_eq_leftLimProcess_of_forall_isCadlag
    (hM : Martingale M 𝓕 μ) (hc : ∀ ω, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ) (t : ι) :
    μ[{ω | τ ω ≤ t}.indicator (stoppedValue M τ) | 𝓕.leftMeasurableSpace τ] =ᵐ[μ]
      {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) := by
  borelize ι
  exact hM.condExp_leftMeasurableSpace_ae_eq_of_rightCont hc hτ t fun hM' hprog hτ' ↦
    hM'.condExp_indicator_stoppedValue_ae_eq_leftLimProcess hprog (.of_forall hc) hτ' t

omit [OrderTopology ι] [SecondCountableTopology ι] [IsFiniteMeasure μ] in
/-- A martingale with almost surely càdlàg paths has, once the null sets are adjoined to the
filtration, a version all of whose paths are càdlàg. -/
private theorem exists_isCadlag_nullAugment (hM : Martingale M 𝓕 μ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω)) :
    ∃ N : ι → Ω → E,
      @Martingale (NullMeasurableSpace Ω μ) E ι _ _ _ _ N (𝓕.nullAugment μ) μ.completion ∧
      (∀ ω, IsCadlag (N · ω)) ∧ M ≡ᵐ[μ] N := by
  have hadapted : StronglyAdapted (𝓕.nullAugment μ) M := fun t ↦
    (hM.stronglyMeasurable t).mono (𝓕.le_nullAugment μ t)
  obtain ⟨N, hN, hNc, hMN⟩ := hadapted.exists_indist_forall_of_ae (P := μ.completion)
    (p := IsCadlag) ⟨_, (continuous_const (y := (0 : E))).isCadlag⟩ (μ.ae_completion ▸ hc)
  exact ⟨N, hM.nullAugment.congr hN fun t ↦ hMN.mono fun _ h ↦ h t, hNc,
    hMN.filter_mono μ.ae_completion.ge⟩

/-- **Left value of a martingale at a predictable time** (Métivier 13.6). Let `M` be a martingale
with almost surely càdlàg paths and `τ` a predictable time. For every time `t`,
`M_{τ−} 1_{τ ≤ t} = E[M_t 1_{τ ≤ t} | 𝓕_{τ−}]` almost surely. The filtration need be neither
right-continuous nor complete. -/
theorem indicator_stoppedValue_leftLimProcess_ae_eq_condExp_of_isPredictableTime
    (hM : Martingale M 𝓕 μ) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ) (t : ι) :
    {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) =ᵐ[μ]
      μ[{ω | τ ω ≤ t}.indicator (M t) | 𝓕.leftMeasurableSpace τ] := by
  obtain ⟨N, hN, hNc, hMN⟩ := hM.exists_isCadlag_nullAugment hc
  have : @IsFiniteMeasure (NullMeasurableSpace Ω μ) (@eventuallyMeasurableSpace Ω mΩ (ae μ) _)
      μ.completion :=
    Measure.completion.isFiniteMeasure μ
  have hτ' : IsPredictableTime (𝓕.nullAugment μ) τ :=
    IsPredictableTime.mono_filtration (𝓕 := 𝓕.monoAmbient le_eventuallyMeasurableSpace)
      (isPredictableTime_iff.2 <| by
        rw [Filtration.predictable_monoAmbient]
        exact isPredictableTime_iff.1 hτ)
      (𝓕.le_nullAugment μ)
  have h := (hN.indicator_leftLimProcess_ae_eq_condExp_of_forall_isCadlag hNc
    hτ' t).filter_mono μ.ae_completion.ge
  erw [𝓕.leftMeasurableSpace_nullAugment μ] at h
  have hce := TauCeti.MeasureTheory.condExp_eventuallyMeasurableSpace_completion (μ := μ)
    (f := {ω | τ ω ≤ t}.indicator (N t)) hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  have hf : {ω | τ ω ≤ t}.indicator (M t) =ᵐ[μ] {ω | τ ω ≤ t}.indicator (N t) := by
    filter_upwards [hMN] with ω hω
    simp only [indicator_apply, hω t]
  have hg : {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) =ᵐ[μ]
      {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess N) τ) := by
    filter_upwards [hMN.leftLimProcess] with ω hω
    simp only [indicator_apply, stoppedValue, hω]
  exact hg.trans (h.trans (hce.trans (condExp_congr_ae hf.symm)))

/-- At a predictable time `τ`, the conditional expectation of the value of a martingale with almost
surely càdlàg paths given the strict past of `τ` is its left value:
`E[M_τ 1_{τ ≤ t} | 𝓕_{τ−}] = M_{τ−} 1_{τ ≤ t}` for every time `t`. The filtration need be neither
right-continuous nor complete. -/
theorem condExp_indicator_stoppedValue_ae_eq_leftLimProcess_of_isPredictableTime
    (hM : Martingale M 𝓕 μ) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ) (t : ι) :
    μ[{ω | τ ω ≤ t}.indicator (stoppedValue M τ) | 𝓕.leftMeasurableSpace τ] =ᵐ[μ]
      {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) := by
  obtain ⟨N, hN, hNc, hMN⟩ := hM.exists_isCadlag_nullAugment hc
  have : @IsFiniteMeasure (NullMeasurableSpace Ω μ) (@eventuallyMeasurableSpace Ω mΩ (ae μ) _)
      μ.completion :=
    Measure.completion.isFiniteMeasure μ
  have hτ' : IsPredictableTime (𝓕.nullAugment μ) τ :=
    IsPredictableTime.mono_filtration (𝓕 := 𝓕.monoAmbient le_eventuallyMeasurableSpace)
      (isPredictableTime_iff.2 <| by
        rw [Filtration.predictable_monoAmbient]
        exact isPredictableTime_iff.1 hτ)
      (𝓕.le_nullAugment μ)
  have h := (hN.condExp_indicator_ae_eq_leftLimProcess_of_forall_isCadlag hNc
    hτ' t).filter_mono μ.ae_completion.ge
  erw [𝓕.leftMeasurableSpace_nullAugment μ] at h
  have hce := TauCeti.MeasureTheory.condExp_eventuallyMeasurableSpace_completion (μ := μ)
    (f := {ω | τ ω ≤ t}.indicator (stoppedValue N τ))
    hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  have hf : {ω | τ ω ≤ t}.indicator (stoppedValue M τ) =ᵐ[μ]
      {ω | τ ω ≤ t}.indicator (stoppedValue N τ) := by
    filter_upwards [hMN] with ω hω
    simp only [indicator_apply, stoppedValue, hω]
  have hg : {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) =ᵐ[μ]
      {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess N) τ) := by
    filter_upwards [hMN.leftLimProcess] with ω hω
    simp only [indicator_apply, stoppedValue, hω]
  exact (condExp_congr_ae hf).trans (hce.symm.trans (h.trans hg.symm))

/-- The left value at a predictable time `τ` of a martingale with almost surely càdlàg paths is
integrable on `{τ ≤ t}`. -/
theorem integrable_indicator_stoppedValue_leftLimProcess_of_isPredictableTime
    (hM : Martingale M 𝓕 μ) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ) (t : ι) :
    Integrable ({ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ)) μ :=
  integrable_condExp.congr
    (hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp_of_isPredictableTime hc hτ t).symm

/-- At a predictable time `τ`, the left value `M_{τ−} 1_{τ ≤ t}` of a martingale with almost surely
càdlàg paths and `M_t 1_{τ ≤ t}` have the same expectation. -/
theorem integral_indicator_stoppedValue_leftLimProcess_of_isPredictableTime
    (hM : Martingale M 𝓕 μ) (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ) (t : ι) :
    ∫ ω, {ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ) ω ∂μ =
      ∫ ω, {ω | τ ω ≤ t}.indicator (M t) ω ∂μ :=
  (integral_congr_ae
    (hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp_of_isPredictableTime hc hτ t)).trans
    (integral_condExp hτ.isStoppingTime.leftMeasurableSpace_le_ambient)

end Martingale

end PredictableTime

/-! ### The time indices `ℝ≥0` and `ℕ` -/

namespace Martingale

variable [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section NNReal

variable {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0}

/-- **Left limit of a càdlàg martingale at a foretellable time**, for the time index `ℝ≥0`: for
every time `t`, `M_{τ−} 1_{τ ≤ t} = E[M_t 1_{τ ≤ t} | 𝓕_{τ−}]` almost surely. -/
theorem indicator_leftLim_ae_eq_condExp (hM : Martingale M 𝓕 μ) (hc : ∀ ω, IsCadlag (M · ω))
    (hτ : TauCeti.IsForetellable 𝓕 τ μ) (t : ℝ≥0) :
    {ω | τ ω ≤ t}.indicator (stoppedValue (fun s ω ↦ (M · ω).leftLim s) τ) =ᵐ[μ]
      μ[{ω | τ ω ≤ t}.indicator (M t) | 𝓕.leftMeasurableSpace τ] := by
  rw [← leftLimProcess_eq_leftLim]
  exact hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp
    (hM.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hc ω).isRightContinuous) (.of_forall hc) hτ t

/-- **A càdlàg martingale does not jump in conditional mean at a foretellable time**, for the time
index `ℝ≥0`: if the jump `(M_τ - M_{τ−}) 1_{τ < ∞}` at the foretellable time `τ` is integrable, then
its conditional expectation given the strict past `𝓕_{τ−}` is zero almost surely. -/
theorem condExp_indicator_sub_leftLim_ae_eq_zero (hM : Martingale M 𝓕 μ)
    (hc : ∀ ω, IsCadlag (M · ω)) (hτ : TauCeti.IsForetellable 𝓕 τ μ)
    (hint : Integrable ({ω | τ ω < ⊤}.indicator
      (stoppedValue M τ - stoppedValue (fun s ω ↦ (M · ω).leftLim s) τ)) μ) :
    μ[{ω | τ ω < ⊤}.indicator (stoppedValue M τ - stoppedValue (fun s ω ↦ (M · ω).leftLim s) τ) |
      𝓕.leftMeasurableSpace τ] =ᵐ[μ] 0 := by
  rw [← leftLimProcess_eq_leftLim] at hint ⊢
  exact hM.condExp_indicator_sub_leftLimProcess_ae_eq_zero
    (hM.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hc ω).isRightContinuous) (.of_forall hc) hτ hint

end NNReal

section Nat

variable {𝓕 : Filtration ℕ mΩ} {M : ℕ → Ω → E} {τ : Ω → WithTop ℕ}

/-- On `ℕ`, the value of a martingale just before a predictable time `τ` is the conditional
expectation of its later values given the strict past of `τ`: for every time `t`,
`M_{τ - 1} 1_{τ ≤ t} = E[M_t 1_{τ ≤ t} | 𝓕_{τ−}]` almost surely, with `M_{0 - 1} = M_0`. -/
theorem indicator_pred_ae_eq_condExp (hM : Martingale M 𝓕 μ) (hτ : IsPredictableTime 𝓕 τ)
    (t : ℕ) :
    {ω | τ ω ≤ WithTop.some t}.indicator (stoppedValue (fun n ↦ M (n - 1)) τ) =ᵐ[μ]
      μ[{ω | τ ω ≤ WithTop.some t}.indicator (M t) | 𝓕.leftMeasurableSpace τ] := by
  have hc (ω : Ω) : IsCadlag (M · ω) := continuous_of_discreteTopology.isCadlag
  simp only [← leftLimProcess_nat]
  exact hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp
    (hM.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hc ω).isRightContinuous) (.of_forall hc) hτ.isForetellable_nat t

/-- **On `ℕ`, the increment of a martingale at a predictable time has zero conditional mean**: if
the increment `(M_τ - M_{τ - 1}) 1_{τ < ∞}` at the predictable time `τ` is integrable, then its
conditional expectation given the strict past `𝓕_{τ−}` is zero almost surely. By the convention
`M_{0 - 1} = M_0`, the increment is zero where `τ = 0`. -/
theorem condExp_indicator_sub_pred_ae_eq_zero (hM : Martingale M 𝓕 μ) (hτ : IsPredictableTime 𝓕 τ)
    (hint : Integrable ({ω | τ ω < ⊤}.indicator
      (stoppedValue M τ - stoppedValue (fun n ↦ M (n - 1)) τ)) μ) :
    μ[{ω | τ ω < ⊤}.indicator (stoppedValue M τ - stoppedValue (fun n ↦ M (n - 1)) τ) |
      𝓕.leftMeasurableSpace τ] =ᵐ[μ] 0 := by
  have hc (ω : Ω) : IsCadlag (M · ω) := continuous_of_discreteTopology.isCadlag
  simp only [← leftLimProcess_nat] at hint ⊢
  exact hM.condExp_indicator_sub_leftLimProcess_ae_eq_zero
    (hM.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hc ω).isRightContinuous) (.of_forall hc) hτ.isForetellable_nat hint

end Nat

end Martingale

end MeasureTheory
