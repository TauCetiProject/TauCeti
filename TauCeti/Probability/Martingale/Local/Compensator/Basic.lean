/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.Probability.Martingale.DoobMeyer.Discrete
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.WithTop

/-!
# Compensators

A *compensator*, or *dual predictable projection*, of a process `A` with values in a normed space is
a predictable process `C` of finite variation and locally integrable variation, vanishing at the
initial time `⊥`, such that `A - C` is a local martingale. This file defines the predicate
`ProbabilityTheory.IsPredictableCompensator A C 𝓕 P` and a chosen compensator
`ProbabilityTheory.compensator A 𝓕 P`, which is `0` if `A` has none. It gives their basic properties
and the behaviour of compensators under linear operations.

Locally integrable variation means that, along some localizing sequence `τ`, the total variation of
the paths of the stopped process `1_{τ n > ⊥} C^{τ n}` has finite expectation.

The time index is a linear order with a least element and the order topology, so that `ℕ`, `ℝ≥0` and
compact intervals are treated together.

## Main definitions

* `ProbabilityTheory.IsPredictableCompensator A C 𝓕 P`: `C` is a compensator of `A`.
* `ProbabilityTheory.compensator A 𝓕 P`: a compensator of `A`, if there is one, and `0` otherwise.

## Main statements

* `ProbabilityTheory.IsPredictableCompensator.isPredictableCompensator_compensator`: if `A` has a
  compensator, then `compensator A 𝓕 P` is one.
* `ProbabilityTheory.IsPredictableCompensator.continuousLinearMap_comp`,
  `ProbabilityTheory.IsPredictableCompensator.add`,
  `ProbabilityTheory.IsPredictableCompensator.sub`: compensators of images by continuous linear
  maps, of sums and of differences.
* `ProbabilityTheory.IsLocalMartingale.isPredictableCompensator_zero`: a local martingale has the
  compensator `0`.
* `MeasureTheory.IsStronglyPredictable.isPredictableCompensator_sub_bot`: a predictable process `A`
  of finite variation and locally integrable variation has the compensator `A - A ⊥`.
* `ProbabilityTheory.isPredictableCompensator_deterministic`: the case of deterministic processes.
* `MeasureTheory.StronglyAdapted.isPredictableCompensator_predictablePart`: in discrete time, the
  predictable part of Doob's decomposition is a compensator.

## Implementation notes

The convention `C ⊥ = 0` is consistent with integrals over `(⊥, t]` and with Doléans measures, which
do not charge `{⊥} × Ω`. The initial value `A ⊥` is then part of the local martingale `A - C`: a
process constant in time with an `𝓕 ⊥`-measurable value is a local martingale, even if that value is
not integrable, and its compensator is `0`. He, Wang and Yan use the convention `C_0 = A_0` instead.

The paths of `compensator A 𝓕 P` are not controlled beyond the defining properties. In particular
they need not be nondecreasing for every `ω` when the paths of `A` are, so results which need this
are stated for an arbitrary compensator with nondecreasing paths.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Basic.lean` by Rémy Degenne, the definitions `IsCompensator` (here
`IsPredictableCompensator`) and `compensator`, and the statements of
`IsLocalMartingale.isCompensator_zero`, `isCompensator_compensator_of_exists`,
`IsCompensator.isCompensator_compensator`, `isStronglyPredictable_compensator`,
`stronglyAdapted_compensator`, `hasFiniteVariation_compensator`,
`hasLocallyIntegrableVariation_compensator`, `compensator_bot`, `isCadlag_compensator` and
`IsCompensator.hasLocallyIntegrableSup_of_monotone`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §14 and §15.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter V, §2.
* J. Jacod, A. N. Shiryaev, *Limit theorems for stochastic processes*, second edition, Springer,
  2003, Chapter I, §3b.
-/

public section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A B C D M : ι → Ω → E}

/-! ### Definitions -/

/-- The process `C` is a **compensator**, or dual predictable projection, of the process `A`: it is
predictable, it has finite variation and locally integrable variation, it vanishes at `⊥`, and
`A - C` is a local martingale. -/
structure IsPredictableCompensator (A C : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- A compensator is predictable. -/
  isStronglyPredictable : IsStronglyPredictable 𝓕 C
  /-- A compensator has finite variation. -/
  hasFiniteVariation : HasFiniteVariation C
  /-- A compensator has locally integrable variation. -/
  locally_lintegral_eVariationOn_lt_top :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 C P
  /-- A compensator vanishes at the initial time, for every `ω`. -/
  bot_eq_zero : C ⊥ = 0
  /-- The difference between a process and its compensator is a local martingale. -/
  isLocalMartingale_sub : IsLocalMartingale (A - C) 𝓕 P

open Classical in
/-- The **compensator**, or dual predictable projection, of the process `A`: a process `C` with
`IsPredictableCompensator A C 𝓕 P`, chosen if there is one, and `0` otherwise. -/
noncomputable def compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : ι → Ω → E :=
  if h : ∃ C, IsPredictableCompensator A C 𝓕 P then h.choose else 0

/-! ### Properties of compensators -/

namespace IsPredictableCompensator

/-- A compensator is adapted. -/
theorem stronglyAdapted (hC : IsPredictableCompensator A C 𝓕 P) : StronglyAdapted 𝓕 C :=
  hC.isStronglyPredictable.stronglyMeasurable_apply

/-- The paths of a compensator with values in a Banach space are càdlàg. -/
theorem isCadlag [CompleteSpace E] (hC : IsPredictableCompensator A C 𝓕 P) (ω : Ω) :
    IsCadlag (C · ω) :=
  hC.hasFiniteVariation.isCadlag ω

/-- A compensator is locally integrable at every time. -/
theorem locally_integrable [SecondCountableTopology ι] (hC : IsPredictableCompensator A C 𝓕 P) :
    Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 C P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hC.locally_lintegral_eVariationOn_lt_top
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n t ↦
    ⟨((hC.stronglyAdapted.stopIndicator hC.hasFiniteVariation.isRightContinuous
      (hτ.isStoppingTime n) t).mono (𝓕.le t)).aestronglyMeasurable, ?_⟩⟩
  -- The stopped process vanishes at `⊥`, so its norm at `t` is at most its variation.
  refine (lintegral_mono fun ω ↦ ?_).trans_lt (h n)
  have h0 : stopIndicator (τ n) C ⊥ ω = 0 := by
    simp [stopIndicator_bot, hC.bot_eq_zero]
  simpa only [h0, edist_zero_right] using
    eVariationOn.edist_le (stopIndicator (τ n) C · ω) (mem_univ t) (mem_univ ⊥)

/-- A real compensator with nondecreasing paths has locally integrable supremum. -/
theorem hasLocallyIntegrableSup_of_monotone [SecondCountableTopology ι] [MeasurableSpace ι]
    [BorelSpace ι] {A C : ι → Ω → ℝ} (hC : IsPredictableCompensator A C 𝓕 P)
    (hC_mono : ∀ ω, Monotone (C · ω)) : HasLocallyIntegrableSup C 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hC.locally_integrable
  refine hasLocallyIntegrableSup_iff.2 (locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩)
  refine HasIntegrableSup.of_monotone ?_ (fun ω ↦ (hC_mono ω).stopIndicator) (fun t ω ↦ ?_) (h n)
  · exact isStable_iff_stopIndicator.1 𝓕.isStable_stronglyMeasurable_uncurry C
      (hC.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod) _
      (hτ.isStoppingTime n)
  · have h_le := (hC_mono ω).stopIndicator (τ := τ n) (bot_le (a := t))
    simpa [stopIndicator_bot, hC.bot_eq_zero] using h_le

end IsPredictableCompensator

/-- The process `0` is a compensator of every local martingale. -/
theorem IsLocalMartingale.isPredictableCompensator_zero (hM : IsLocalMartingale M 𝓕 P) :
    IsPredictableCompensator M 0 𝓕 P where
  isStronglyPredictable := isStronglyPredictable_const 𝓕 0
  hasFiniteVariation := hasFiniteVariation_zero
  locally_lintegral_eVariationOn_lt_top :=
    .of_prop (by simp [eVariationOn.constant_on])
  bot_eq_zero := rfl
  isLocalMartingale_sub := by simpa only [sub_zero] using hM

/-! ### The chosen compensator -/

section Compensator

/-- If `A` has a compensator, then `compensator A 𝓕 P` is one. -/
theorem isPredictableCompensator_compensator_of_exists
    (h : ∃ C, IsPredictableCompensator A C 𝓕 P) :
    IsPredictableCompensator A (compensator A 𝓕 P) 𝓕 P := by
  rw [compensator, dite_eq_left h]
  exact h.choose_spec

/-- If `A` has a compensator, then `compensator A 𝓕 P` is one. -/
theorem IsPredictableCompensator.isPredictableCompensator_compensator
    (hC : IsPredictableCompensator A C 𝓕 P) :
    IsPredictableCompensator A (compensator A 𝓕 P) 𝓕 P :=
  isPredictableCompensator_compensator_of_exists ⟨C, hC⟩

/-- The process `compensator A 𝓕 P` is `0` if `A` has no compensator. -/
theorem compensator_of_not_exists (h : ¬ ∃ C, IsPredictableCompensator A C 𝓕 P) :
    compensator A 𝓕 P = 0 :=
  dite_eq_right h

/-- Whether or not `A` has a compensator, `compensator A 𝓕 P` is a compensator of some process. -/
private theorem exists_isPredictableCompensator_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : ∃ B, IsPredictableCompensator B (compensator A 𝓕 P) 𝓕 P := by
  by_cases h : ∃ C, IsPredictableCompensator A C 𝓕 P
  · exact ⟨A, isPredictableCompensator_compensator_of_exists h⟩
  · rw [compensator_of_not_exists h]
    exact ⟨0, ((martingale_zero E 𝓕 P).isLocalMartingale
      fun _ ↦ IsCadlag.const).isPredictableCompensator_zero⟩

/-- The compensator is predictable. -/
theorem isStronglyPredictable_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    IsStronglyPredictable 𝓕 (compensator A 𝓕 P) :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.isStronglyPredictable

/-- The compensator is adapted. -/
theorem stronglyAdapted_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    StronglyAdapted 𝓕 (compensator A 𝓕 P) :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.stronglyAdapted

/-- The compensator has finite variation. -/
theorem hasFiniteVariation_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    HasFiniteVariation (compensator A 𝓕 P) :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.hasFiniteVariation

/-- The compensator has locally integrable variation. -/
theorem locally_lintegral_eVariationOn_compensator_lt_top (A : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 (compensator A 𝓕 P) P :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec
    |>.locally_lintegral_eVariationOn_lt_top

/-- The compensator vanishes at the initial time. -/
@[simp]
theorem compensator_bot (A : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    compensator A 𝓕 P ⊥ = 0 :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.bot_eq_zero

/-- The paths of the compensator of a process with values in a Banach space are càdlàg. -/
theorem isCadlag_compensator [CompleteSpace E] (A : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (ω : Ω) : IsCadlag (compensator A 𝓕 P · ω) :=
  (hasFiniteVariation_compensator A 𝓕 P).isCadlag ω

end Compensator

/-! ### Linear operations -/

namespace IsPredictableCompensator

variable [CompleteSpace E]

/-- If `C` is a compensator of `A` and `L` is a continuous linear map between Banach spaces, then
`L ∘ C` is a compensator of `L ∘ A`. -/
theorem continuousLinearMap_comp [CompleteSpace F] (hC : IsPredictableCompensator A C 𝓕 P)
    (L : E →L[ℝ] F) :
    IsPredictableCompensator (fun t ω ↦ L (A t ω)) (fun t ω ↦ L (C t ω)) 𝓕 P where
  isStronglyPredictable := hC.isStronglyPredictable.continuous_comp L.continuous
  hasFiniteVariation := hC.hasFiniteVariation.continuousLinearMap_comp L
  locally_lintegral_eVariationOn_lt_top := by
    refine hC.locally_lintegral_eVariationOn_lt_top.map L (map_zero L) fun Y hY ↦ ?_
    calc ∫⁻ ω, eVariationOn (fun t ↦ L (Y t ω)) univ ∂P
      _ ≤ ∫⁻ ω, ‖L‖₊ * eVariationOn (Y · ω) univ ∂P := lintegral_mono fun ω ↦
        L.lipschitzWith.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ (Y · ω) univ)
      _ = ‖L‖₊ * ∫⁻ ω, eVariationOn (Y · ω) univ ∂P := lintegral_const_mul' _ _ (by finiteness)
      _ < ∞ := by finiteness
  bot_eq_zero := by
    ext ω
    simp [hC.bot_eq_zero]
  isLocalMartingale_sub := by
    convert hC.isLocalMartingale_sub.continuousLinearMap_comp L using 1
    ext t ω
    simp

/-- If `C` is a compensator of `A`, then `c • C` is a compensator of `c • A`. -/
protected theorem const_smul (hC : IsPredictableCompensator A C 𝓕 P) (c : ℝ) :
    IsPredictableCompensator (c • A) (c • C) 𝓕 P :=
  hC.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ E)

/-- If `C` is a compensator of `A`, then `-C` is a compensator of `-A`. -/
protected theorem neg (hC : IsPredictableCompensator A C 𝓕 P) :
    IsPredictableCompensator (-A) (-C) 𝓕 P := by
  simpa only [neg_smul, one_smul] using hC.const_smul (-1)

variable [SecondCountableTopology ι]

/-- The sum of a compensator of `A` and a compensator of `B` is a compensator of `A + B`. -/
protected theorem add [IsFiniteMeasure P] (hC : IsPredictableCompensator A C 𝓕 P)
    (hD : IsPredictableCompensator B D 𝓕 P) : IsPredictableCompensator (A + B) (C + D) 𝓕 P where
  isStronglyPredictable := hC.isStronglyPredictable.add hD.isStronglyPredictable
  hasFiniteVariation := hC.hasFiniteVariation.add hD.hasFiniteVariation
  locally_lintegral_eVariationOn_lt_top := by
    have h_stable : IsStable 𝓕 fun Y : ι → Ω → E ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞ :=
      isStable_iff_stopIndicator.2 fun Y hY τ _ ↦ (lintegral_mono fun ω ↦
        eVariationOn_stopIndicator_le τ Y ω isLowerSet_univ).trans_lt hY
    have h_reg := 𝓕.isStable_stronglyAdapted_hasFiniteVariation (E := E)
    refine Locally.map₂ (h_stable.and h_reg) h_stable
      ((h_reg.locally_and_iff_of_prop ⟨hC.stronglyAdapted, hC.hasFiniteVariation⟩).2
        hC.locally_lintegral_eVariationOn_lt_top)
      hD.locally_lintegral_eVariationOn_lt_top (· + ·) (add_zero 0) fun Y Z hY hZ ↦ ?_
    -- Regularity of `Y` makes its variation a measurable function of `ω`.
    have hY_meas : Measurable fun ω ↦ eVariationOn (Y · ω) univ :=
      measurable_eVariationOn_of_isRightContinuousOn (fun t _ ↦ (hY.2.1 t).mono (𝓕.le t))
        fun ω ↦ (hY.2.2.isRightContinuous ω).isRightContinuousOn
    calc ∫⁻ ω, eVariationOn (fun t ↦ Y t ω + Z t ω) univ ∂P
      _ ≤ ∫⁻ ω, eVariationOn (Y · ω) univ + eVariationOn (Z · ω) univ ∂P :=
        lintegral_mono fun ω ↦ eVariationOn.add_le (f := (Y · ω)) (g := (Z · ω))
      _ = ∫⁻ ω, eVariationOn (Y · ω) univ ∂P + ∫⁻ ω, eVariationOn (Z · ω) univ ∂P :=
        lintegral_add_left hY_meas _
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hY.1, hZ⟩
  bot_eq_zero := by
    rw [Pi.add_apply, hC.bot_eq_zero, hD.bot_eq_zero, add_zero]
  isLocalMartingale_sub := by
    have h_stable := 𝓕.isStable_martingale_isCadlag (P := P) (E := E)
    rw [add_sub_add_comm]
    exact isLocalMartingale_iff.2 <| Locally.map₂ h_stable h_stable
      (isLocalMartingale_iff.1 hC.isLocalMartingale_sub)
      (isLocalMartingale_iff.1 hD.isLocalMartingale_sub) (· + ·) (add_zero 0)
      fun Y Z hY hZ ↦ ⟨hY.1.add hZ.1, fun ω ↦ (hY.2 ω).add (hZ.2 ω)⟩

/-- The difference of a compensator of `A` and a compensator of `B` is a compensator of `A - B`. -/
protected theorem sub [IsFiniteMeasure P] (hC : IsPredictableCompensator A C 𝓕 P)
    (hD : IsPredictableCompensator B D 𝓕 P) : IsPredictableCompensator (A - B) (C - D) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hC.add hD.neg

/-- Adding a local martingale to a process does not change its compensators. -/
theorem add_isLocalMartingale [IsFiniteMeasure P] (hC : IsPredictableCompensator A C 𝓕 P)
    (hM : IsLocalMartingale M 𝓕 P) : IsPredictableCompensator (A + M) C 𝓕 P := by
  simpa only [add_zero] using hC.add hM.isPredictableCompensator_zero

end IsPredictableCompensator

/-- A predictable process `A` with finite variation and locally integrable variation has the
compensator `A - A ⊥`. The initial value `A ⊥` need not be integrable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.isPredictableCompensator_sub_bot
    [CompleteSpace E] [SigmaFiniteFiltration P 𝓕] (hA : IsStronglyPredictable 𝓕 A)
    (hA_fv : HasFiniteVariation A)
    (hA_int : Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 A P) :
    IsPredictableCompensator A (A - fun _ ↦ A ⊥) 𝓕 P where
  isStronglyPredictable := by
    rw [sub_eq_add_neg]
    exact hA.add (isStronglyPredictable_const_bot (hA.stronglyMeasurable_apply ⊥)).neg
  hasFiniteVariation := hA_fv.sub_const (A ⊥)
  locally_lintegral_eVariationOn_lt_top := by
    obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hA_int
    refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ (lintegral_mono fun ω ↦ ?_).trans_lt (h n)⟩
    rw [stopIndicator_sub, stopIndicator_const]
    refine (eVariationOn.sub_le (f := (stopIndicator (τ n) A · ω))
      (g := fun _ ↦ {ω | ⊥ < τ n ω}.indicator (A ⊥) ω)).trans_eq ?_
    rw [eVariationOn.constant_on (f := fun _ ↦ {ω | ⊥ < τ n ω}.indicator (A ⊥) ω), add_zero]
    exact subsingleton_singleton.anti (image_subset_iff.2 fun _ _ ↦ rfl)
  bot_eq_zero := sub_self _
  isLocalMartingale_sub := by
    rw [sub_sub_cancel]
    exact isLocalMartingale_const_of_stronglyMeasurable (hA.stronglyMeasurable_apply ⊥)

/-! ### Deterministic processes and discrete time -/

section Examples

omit [NormedSpace ℝ E] in
/-- A process whose variation on each initial segment `Iic t` has finite expectation has locally
integrable variation. The localizing sequence consists of deterministic times. -/
private theorem locally_lintegral_eVariationOn_lt_top_of_forall_Iic [SecondCountableTopology ι]
    (hA : ∀ t, ∫⁻ ω, eVariationOn (A · ω) (Iic t) ∂P < ∞) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 A P := by
  obtain ⟨T, hT_mono, hT_top, hT⟩ := WithTop.exists_monotone_tendsto_top_min_eq (ι := ι)
  refine locally_iff_stopIndicator.2 ⟨fun n _ ↦ T n,
    { isStoppingTime n := by simp [IsStoppingTime]
      mono := ae_of_all _ fun _ ↦ hT_mono
      tendsto_top := ae_of_all _ fun _ ↦ hT_top }, fun n ↦ ?_⟩
  obtain ⟨w, hw⟩ := hT n
  refine (lintegral_mono fun ω ↦ ?_).trans_lt (hA w)
  by_cases h : ⊥ < T n
  · -- The path stopped at `T n` is the path composed with `min w`.
    have h_eq : (stopIndicator (fun _ ↦ T n) A · ω) = (A · ω) ∘ (min w ·) := by
      ext t
      rw [stopIndicator_apply, ite_eq_left h, hw t, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe, Function.comp_apply]
    rw [h_eq]
    exact eVariationOn.comp_le_of_monotoneOn _ _ (fun _ _ _ _ hst ↦ min_le_min_left w hst)
      fun _ _ ↦ min_le_left _ _
  · simp [stopIndicator_apply, h, eVariationOn.constant_on]

/-- A deterministic process `(t, ω) ↦ a t`, where `a` is right-continuous with locally bounded
variation, has the compensator `a - a ⊥`. In particular a compensator may jump. -/
theorem isPredictableCompensator_deterministic [SecondCountableTopology ι] [CompleteSpace E]
    [IsFiniteMeasure P] {a : ι → E} (ha : LocallyBoundedVariationOn a univ)
    (ha_rc : IsRightContinuous a) :
    IsPredictableCompensator (fun t _ ↦ a t) (fun t _ ↦ a t - a ⊥) 𝓕 P := by
  borelize ι
  -- Right-continuity gives the measurability of `a`, seen as an adapted process on a point.
  have h_prog : IsStronglyProgressive (⊥ : Filtration ι (⊤ : MeasurableSpace Unit)) fun t _ ↦ a t :=
    StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      (fun _ ↦ stronglyMeasurable_const) fun _ ↦ ha_rc
  have ha_meas : StronglyMeasurable a :=
    h_prog.stronglyMeasurable_uncurry.comp_measurable
      (measurable_id.prodMk (measurable_const (a := ())))
  refine IsStronglyPredictable.isPredictableCompensator_sub_bot
    (A := fun t (_ : Ω) ↦ a t) (ha_meas.comp_measurable 𝓕.measurable_fst_predictable)
    ⟨fun _ ↦ ha_rc, fun _ ↦ ha⟩ (locally_lintegral_eVariationOn_lt_top_of_forall_Iic fun t ↦ ?_)
  rw [lintegral_const, ← Icc_bot, ← univ_inter (Icc ⊥ t)]
  exact ENNReal.mul_lt_top (ha ⊥ t (mem_univ _) (mem_univ _)).lt_top (measure_lt_top P _)

/-- **The compensator in discrete time.** The predictable part
`n ↦ ∑ k ∈ range n, P[A (k + 1) - A k | 𝓕 k]` of Doob's decomposition of an adapted integrable
process `A` with values in a Banach space is a compensator of `A`. -/
theorem _root_.MeasureTheory.StronglyAdapted.isPredictableCompensator_predictablePart
    [CompleteSpace E] {𝓕 : Filtration ℕ mΩ} [SigmaFiniteFiltration P 𝓕] {A : ℕ → Ω → E}
    (hA : StronglyAdapted 𝓕 A) (hA_int : ∀ n, Integrable (A n) P) :
    IsPredictableCompensator A (predictablePart A 𝓕 P) 𝓕 P where
  isStronglyPredictable := .of_measurable_add_one
    (by simpa only [predictablePart_zero] using stronglyMeasurable_zero)
    stronglyAdapted_predictablePart
  hasFiniteVariation := hasFiniteVariation_of_locallyFiniteOrder _
  locally_lintegral_eVariationOn_lt_top := by
    refine locally_lintegral_eVariationOn_lt_top_of_forall_Iic fun n ↦ ?_
    have h_int (k : ℕ) := integrable_predictablePart (ℱ := 𝓕) hA_int k
    -- The variation up to `n` is the sum of the norms of the first `n` increments.
    have h_var (ω : Ω) : eVariationOn (predictablePart A 𝓕 P · ω) (Iic n) =
        ∑ k ∈ Finset.range n, ‖(predictablePart A 𝓕 P k - predictablePart A 𝓕 P (k + 1)) ω‖ₑ := by
      have h_sum := eVariationOn.sum' (predictablePart A 𝓕 P · ω) monotone_id (n := n)
      simp only [id] at h_sum
      rw [← Icc_bot, bot_eq_zero, ← h_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(Order.covBy_add_one k).Icc_eq, eVariationOn.pair, eDist_eq_eNorm_sub, Pi.sub_apply]
    simp only [h_var]
    rw [lintegral_finsetSum' _ fun k _ ↦
      ((h_int k).sub (h_int (k + 1))).aestronglyMeasurable.eNorm]
    exact ENNReal.sum_lt_top.2 fun k _ ↦ ((h_int k).sub (h_int (k + 1))).hasFiniteIntegral
  bot_eq_zero := predictablePart_zero
  isLocalMartingale_sub := (martingale_martingalePart hA hA_int).isLocalMartingale
    (hasFiniteVariation_of_locallyFiniteOrder _).isCadlag

end Examples

end ProbabilityTheory
