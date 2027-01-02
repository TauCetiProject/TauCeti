/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.FiniteVariation
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.Probability.Process.FiniteVariation.Localization
import TauCeti.Probability.Process.LocalProperty.Measurability
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination

/-!
# Processes of integrable and locally integrable variation

This file defines the processes of integrable variation and of locally integrable variation, which
refine the processes of finite variation (`TauCeti.HasFiniteVariation`). For a filtration `𝓕` and a
measure `P`, the convention used here is

* `𝒜`, the adapted processes of integrable variation:
  `StronglyAdapted 𝓕 X ∧ HasIntegrableVariation X P`;
* `𝒜_loc`, the adapted processes of locally integrable variation:
  `StronglyAdapted 𝓕 X ∧ HasLocallyIntegrableVariation X 𝓕 P`.

The variation of a path does not include its initial value, and neither class restricts that value.
Unlike in Jacod and Shiryaev's book, `X ⊥` need not be `0`. It need not be integrable either, so the
values of a process of integrable variation need not be integrable. The process
`fun t ω ↦ X t ω - X ⊥ ω`, which vanishes at `⊥`, is in the same class as `X`: take `c = X ⊥` in
`HasIntegrableVariation.sub_const` and `HasLocallyIntegrableVariation.sub_const`.

Integrable variation bounds the expected total variation over the whole time set, not over each
`[⊥, t]`. When the time set has a countable cofinal subset (`atTop` is countably generated), as `ℕ`
and `ℝ≥0` do, a process of finite variation whose variation on each `[⊥, t]` has finite expectation
has locally integrable variation
(`HasFiniteVariation.hasLocallyIntegrableVariation_of_lintegral_eVariationOn_Iic_lt_top`). If the
measure is σ-finite on the initial σ-algebra, it suffices that these variations are bounded by
finite constants, up to random variables with finite integrals
(`HasFiniteVariation.hasLocallyIntegrableVariation_of_eVariationOn_Iic_le`).

## Main definitions

* `TauCeti.HasIntegrableVariation X P`: `X` has finite variation and its total variation has finite
  expectation.
* `TauCeti.HasLocallyIntegrableVariation X 𝓕 P`: `X` has integrable variation locally.

## Main statements

* `TauCeti.HasIntegrableVariation.integrable_sub`: an increment of a process of integrable
  variation is integrable if it is a.e. strongly measurable.
* `TauCeti.HasIntegrableVariation.variationProcess`: the variation process of a process of
  integrable variation has integrable variation.
* `TauCeti.HasIntegrableVariation.ae_boundedVariationOn`: if the order topology of the time index is
  second-countable, almost every path of a process of integrable variation with a.e. strongly
  measurable values has finite total variation.
* `TauCeti.hasIntegrableVariation_setIntegral_Ioc`: the accumulated integral of a process over
  `(a, t]`, against measures which may depend on the sample, has integrable variation if every path
  is integrable on every `(a, b]` and the expectation of the integral of its norm over `(a, ∞)` is
  finite, for an order-closed topology on the time index whose open sets are measurable and whose
  right neighbourhoods `𝓝[>] t` are countably generated.
* `TauCeti.HasIntegrableVariation.stopIndicator`: stopping at any random time preserves integrable
  variation.
* `TauCeti.HasFiniteVariation.hasIntegrableVariation_stopIndicator_iff`: a process of finite
  variation stopped at `τ` has integrable variation iff its variation up to `τ` has finite
  expectation.
* `MeasureTheory.Filtration.isStable_hasIntegrableVariation` and
  `MeasureTheory.Filtration.isStable_hasLocallyIntegrableVariation`: stability under stopping.
* `TauCeti.HasIntegrableVariation.of_edist_le` and
  `TauCeti.HasLocallyIntegrableVariation.of_edist_le`: a process whose increments are dominated
  by those of a process of (locally) integrable variation has (locally) integrable variation.
* `TauCeti.HasLocallyIntegrableVariation.exists_monotone_ae_eq`: a process of locally integrable
  variation with almost surely nondecreasing paths has a version all of whose paths are
  nondecreasing and right-continuous.
* `LipschitzWith.comp_hasIntegrableVariation` and
  `LipschitzWith.comp_hasLocallyIntegrableVariation`: images by Lipschitz maps, from which follow
  negation, scalar multiples and continuous linear maps.
* `TauCeti.HasIntegrableVariation.add` and `TauCeti.HasIntegrableVariation.sub`: sums and
  differences of processes of integrable variation.
* `TauCeti.HasLocallyIntegrableVariation.add` and `TauCeti.HasLocallyIntegrableVariation.sub`: sums
  and differences of processes of locally integrable variation.
* `TauCeti.HasLocallyIntegrableVariation.locally_integrable` and
  `TauCeti.HasLocallyIntegrableVariation.locally_integrable_of_isStronglyPredictable`: a process of
  locally integrable variation with an integrable initial value is locally integrable at every time,
  if its values are almost everywhere strongly measurable and the time set is second-countable, or
  if it is predictable.
* `TauCeti.hasLocallyIntegrableVariation_of_integrable`: in discrete time, every process which is
  integrable at every time has locally integrable variation.

## Implementation notes

The lower Lebesgue integral need not be subadditive when neither function is measurable, so the sum
of two processes of integrable variation is treated under the sufficient assumption that the total
variation of the first one is almost everywhere measurable. On a second-countable time set with its
order topology, this holds for a process of finite variation with strongly measurable values, by
`TauCeti.measurable_eVariationOn_of_isRightContinuousOn`. For locally integrable variation on such a
time set, it suffices that the values of the first process are almost everywhere strongly
measurable: almost all its paths are right-continuous
(`TauCeti.HasLocallyIntegrableVariation.ae_isRightContinuous`), so the values of the stopped
processes are almost everywhere strongly measurable too.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §15.1 and §23.2.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, §I.3a.

## Provenance

The definitions and several statements and proofs are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/Process.lean` by Rémy Degenne.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  [TopologicalSpace ι]

section Defs

variable [TopologicalSpace E] [WeakPseudoEMetricSpace E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}

/-- A process has integrable variation if it has finite variation and the expectation of its total
variation over the whole time set is finite. The variation does not include the initial value, which
need be neither `0` nor integrable. Together with adaptedness, this defines the class `𝒜`. -/
structure HasIntegrableVariation (X : ι → Ω → E) (P : Measure Ω := by volume_tac) : Prop where
  /-- A process of integrable variation has finite variation. -/
  hasFiniteVariation : HasFiniteVariation X
  /-- The expectation of the total variation is finite. -/
  lintegral_eVariationOn_lt_top : ∫⁻ ω, eVariationOn (X · ω) univ ∂P < ∞

/-- A process has locally integrable variation if it has integrable variation locally, in the
sense of `ProbabilityTheory.Locally`. The initial value need be neither `0` nor integrable. Together
with adaptedness, this defines the class `𝒜_loc`. -/
def HasLocallyIntegrableVariation [OrderBot ι] [OrderTopology ι] [Zero E] (X : ι → Ω → E)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) : Prop :=
  Locally (HasIntegrableVariation · P) 𝓕 X P

/-- The definition of `HasLocallyIntegrableVariation` through `ProbabilityTheory.Locally`, which
gives access to the general results on local properties. -/
theorem hasLocallyIntegrableVariation_def [OrderBot ι] [OrderTopology ι] [Zero E] :
    HasLocallyIntegrableVariation X 𝓕 P ↔ Locally (HasIntegrableVariation · P) 𝓕 X P :=
  Iff.rfl

/-- A process has locally integrable variation iff, along some localizing sequence `τ n`, every
process `stopIndicator (τ n) X` has integrable variation. -/
theorem hasLocallyIntegrableVariation_iff [OrderBot ι] [OrderTopology ι] [Zero E] :
    HasLocallyIntegrableVariation X 𝓕 P ↔ ∃ τ : ℕ → Ω → WithTop ι,
      IsLocalizingSequence 𝓕 τ P ∧ ∀ n, HasIntegrableVariation (stopIndicator (τ n) X) P :=
  locally_iff_stopIndicator

/-- A process of integrable variation has locally integrable variation. -/
theorem HasIntegrableVariation.hasLocallyIntegrableVariation [OrderBot ι] [OrderTopology ι]
    [Zero E] (hX : HasIntegrableVariation X P) : HasLocallyIntegrableVariation X 𝓕 P :=
  Locally.of_prop hX

/-- A process constant in time has integrable variation, whatever its integrability. -/
@[simp]
theorem hasIntegrableVariation_const_fun (f : Ω → E) :
    HasIntegrableVariation (fun _ ↦ f : ι → Ω → E) P where
  hasFiniteVariation := hasFiniteVariation_const_fun f
  lintegral_eVariationOn_lt_top := by simp

/-- The zero process has integrable variation. -/
@[simp]
theorem hasIntegrableVariation_zero [Zero E] : HasIntegrableVariation (0 : ι → Ω → E) P :=
  hasIntegrableVariation_const_fun 0

/-- A process constant in time has locally integrable variation. -/
@[simp]
theorem hasLocallyIntegrableVariation_const_fun [OrderBot ι] [OrderTopology ι] [Zero E]
    (f : Ω → E) : HasLocallyIntegrableVariation (fun _ ↦ f : ι → Ω → E) 𝓕 P :=
  (hasIntegrableVariation_const_fun f).hasLocallyIntegrableVariation

/-- The zero process has locally integrable variation. -/
@[simp]
theorem hasLocallyIntegrableVariation_zero [OrderBot ι] [OrderTopology ι] [Zero E] :
    HasLocallyIntegrableVariation (0 : ι → Ω → E) 𝓕 P :=
  hasLocallyIntegrableVariation_const_fun 0

end Defs

/-- The variation process, from any starting time, of a process of integrable variation has
integrable variation. -/
protected theorem HasIntegrableVariation.variationProcess [OrderTopology ι] [PseudoEMetricSpace E]
    {X : ι → Ω → E} (hX : HasIntegrableVariation X P) (a : ι) :
    HasIntegrableVariation (TauCeti.variationProcess X a) P :=
  ⟨hX.hasFiniteVariation.variationProcess a, (lintegral_congr fun ω ↦
    (hX.hasFiniteVariation.locallyBoundedVariationOn ω).eVariationOn_variationProcess a).trans_lt
      hX.lintegral_eVariationOn_lt_top⟩

/-- On a time index with a second-countable order topology, almost every path of a process of
integrable variation with a.e. strongly measurable values has finite total variation. -/
theorem HasIntegrableVariation.ae_boundedVariationOn [OrderTopology ι] [SecondCountableTopology ι]
    [PseudoEMetricSpace E] {X : ι → Ω → E} (hX : HasIntegrableVariation X P)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P) : ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) univ :=
  (ae_lt_top' (aemeasurable_eVariationOn_of_ae_isRightContinuousOn (fun t _ ↦ hXm t)
    (ae_of_all _ fun ω ↦ (hX.hasFiniteVariation.isRightContinuous ω).isRightContinuousOn))
      hX.lintegral_eVariationOn_lt_top.ne).mono fun _ h ↦ h.ne

/-- The accumulated integral `∫ s in Ioc a t, g s ω ∂μ ω`, against a measure `μ ω` which may depend
on the sample, has integrable variation if every path `g · ω` is integrable on every `(a, b]` for
`μ ω` and the expectation of the integral of `‖g · ω‖` over `(a, ∞)` is finite. The topology of the
time index is assumed to be order-closed, with measurable open sets and countably generated right
neighbourhoods `𝓝[>] t`. No measurability in `ω` is assumed, and the measures may have atoms. -/
theorem hasIntegrableVariation_setIntegral_Ioc [OrderClosedTopology ι] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] [∀ t : ι, (𝓝[>] t).IsCountablyGenerated] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Ω → Measure ι} {g : ι → Ω → E} {a : ι}
    (h_int : ∀ ω b, IntegrableOn (g · ω) (Ioc a b) (μ ω))
    (h : ∫⁻ ω, ∫⁻ s in Ioi a, ‖g s ω‖ₑ ∂μ ω ∂P < ∞) :
    HasIntegrableVariation (fun t ω ↦ ∫ s in Ioc a t, g s ω ∂μ ω) P where
  hasFiniteVariation := ⟨fun ω ↦ isRightContinuous_integral_Ioc (h_int ω), fun ω _ c _ _ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVariationOn.mono _ (inter_subset_right.trans Icc_subset_Iic_self)).trans
        (h_int ω c).eVariationOn_integral_Ioc_le)⟩
  lintegral_eVariationOn_lt_top := (lintegral_mono fun ω ↦
    eVariationOn_integral_Ioc_le_lintegral fun b ↦ (h_int ω b).aestronglyMeasurable).trans_lt h

section Stopping

variable [OrderBot ι] [TopologicalSpace E] [WeakPseudoEMetricSpace E] [Zero E]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}

/-- For a process of finite variation, the process stopped at `τ` has integrable variation iff the
variation of the process up to `τ` has finite expectation. -/
theorem HasFiniteVariation.hasIntegrableVariation_stopIndicator_iff
    [OrderClosedTopology ι] (hX : HasFiniteVariation X) (τ : Ω → WithTop ι) :
    HasIntegrableVariation (MeasureTheory.stopIndicator τ X) P ↔
      ∫⁻ ω, eVariationOn (X · ω) {t | (t : WithTop ι) ≤ τ ω} ∂P < ∞ := by
  have h (ω : Ω) := eVariationOn_stopIndicator τ X ω isLowerSet_univ
  simp only [univ_inter] at h
  simp_rw [← h]
  exact ⟨fun hτ ↦ hτ.lintegral_eVariationOn_lt_top, fun hτ ↦ ⟨hX.stopIndicator τ, hτ⟩⟩

/-- Stopping a process of integrable variation at a random time, which need not be a stopping time,
gives a process of integrable variation. -/
theorem HasIntegrableVariation.stopIndicator [OrderClosedTopology ι]
    (hX : HasIntegrableVariation X P) (τ : Ω → WithTop ι) :
    HasIntegrableVariation (stopIndicator τ X) P where
  hasFiniteVariation := hX.hasFiniteVariation.stopIndicator τ
  lintegral_eVariationOn_lt_top :=
    (lintegral_mono fun ω ↦ eVariationOn_stopIndicator_le τ X ω isLowerSet_univ).trans_lt
      hX.lintegral_eVariationOn_lt_top

/-- The processes of integrable variation form a stable class. -/
theorem _root_.MeasureTheory.Filtration.isStable_hasIntegrableVariation [OrderClosedTopology ι]
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ HasIntegrableVariation X P :=
  isStable_iff_stopIndicator.2 fun _ hX τ _ ↦ hX.stopIndicator τ

/-- The processes of locally integrable variation form a stable class. -/
theorem _root_.MeasureTheory.Filtration.isStable_hasLocallyIntegrableVariation [OrderTopology ι]
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ HasLocallyIntegrableVariation X 𝓕 P :=
  (𝓕.isStable_hasIntegrableVariation P).locally

/-- On a time set with a countable cofinal subset (`atTop` is countably generated), such as `ℕ` or
`ℝ≥0`, if the variation of a process of finite variation on every `[⊥, t]` has finite expectation,
then the process has locally integrable variation: deterministic times localize it. -/
theorem HasFiniteVariation.hasLocallyIntegrableVariation_of_lintegral_eVariationOn_Iic_lt_top
    [OrderTopology ι] [(atTop : Filter ι).IsCountablyGenerated] (hX : HasFiniteVariation X)
    (h : ∀ t, ∫⁻ ω, eVariationOn (X · ω) (Iic t) ∂P < ∞) :
    HasLocallyIntegrableVariation X 𝓕 P := by
  obtain ⟨T, hT, hT_min⟩ := exists_isLocalizingSequence_const 𝓕 P
  refine hasLocallyIntegrableVariation_iff.2 ⟨_, hT, fun n ↦ ?_⟩
  obtain ⟨t, ht⟩ := hT_min n
  refine (hX.hasIntegrableVariation_stopIndicator_iff _).2 <|
    (lintegral_mono fun ω ↦ eVariationOn.mono _ fun s hs ↦ ?_).trans_lt (h t)
  exact min_eq_right_iff.1 (WithTop.coe_inj.1 ((ht s).symm.trans (min_eq_left hs)))

/-- Let `P` be σ-finite on the initial σ-algebra, on a time set with a countable cofinal subset. If
the variation of a process of finite variation on every `[⊥, t]` is almost surely at most a finite
constant plus a random variable with finite integral, then the process has locally integrable
variation. The constants need not be integrable. -/
theorem HasFiniteVariation.hasLocallyIntegrableVariation_of_eVariationOn_Iic_le
    [OrderTopology ι] [(atTop : Filter ι).IsCountablyGenerated] [SigmaFinite (P.trim (𝓕.le ⊥))]
    (hX : HasFiniteVariation X) {r : ι → ℝ≥0∞} (hr : ∀ t, r t ≠ ∞) {C : ι → Ω → ℝ≥0∞}
    (hC : ∀ t, ∫⁻ ω, C t ω ∂P < ∞)
    (hle : ∀ t, ∀ᵐ ω ∂P, eVariationOn (X · ω) (Iic t) ≤ r t + C t ω) :
    HasLocallyIntegrableVariation X 𝓕 P := by
  obtain ⟨T, hT, hT_min⟩ := exists_isLocalizingSequence_const 𝓕 P
  choose t ht using hT_min
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 <|
    hT.locally_lintegral_eVariationOn_lt_top_of_le (X := X) (fun n ↦ hr (t n)) (fun n ↦ hC (t n))
      fun n ↦ by
        filter_upwards [hle (t n)] with ω hω
        rw [eVariationOn_stopIndicator _ _ _ isLowerSet_univ, univ_inter]
        refine (eVariationOn.mono _ fun s hs ↦ ?_).trans hω
        exact min_eq_right_iff.1 (WithTop.coe_inj.1 ((ht n s).symm.trans (min_eq_left hs)))
  exact hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦ ⟨hX.stopIndicator (τ n), h n⟩⟩

end Stopping

section Lipschitz

variable [PseudoEMetricSpace E] [PseudoEMetricSpace F] {X : ι → Ω → E} {g : E → F} {C : ℝ≥0}

/-- The image of a process of integrable variation by a Lipschitz map has integrable variation. -/
theorem _root_.LipschitzWith.comp_hasIntegrableVariation (hg : LipschitzWith C g)
    (hX : HasIntegrableVariation X P) : HasIntegrableVariation (fun t ω ↦ g (X t ω)) P where
  hasFiniteVariation := hg.comp_hasFiniteVariation hX.hasFiniteVariation
  lintegral_eVariationOn_lt_top := calc
    ∫⁻ ω, eVariationOn (fun t ↦ g (X t ω)) univ ∂P
      ≤ ∫⁻ ω, C * eVariationOn (X · ω) univ ∂P := lintegral_mono fun _ ↦
        hg.lipschitzOnWith.comp_eVariationOn_le (t := univ) (mapsTo_univ _ _)
    _ = C * ∫⁻ ω, eVariationOn (X · ω) univ ∂P := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hX.lintegral_eVariationOn_lt_top

/-- The image of a process of locally integrable variation by a Lipschitz map has locally
integrable variation. The map need not send `0` to `0`. -/
theorem _root_.LipschitzWith.comp_hasLocallyIntegrableVariation [OrderBot ι] [OrderTopology ι]
    [Zero E] [Zero F] {𝓕 : Filtration ι mΩ} (hg : LipschitzWith C g)
    (hX : HasLocallyIntegrableVariation X 𝓕 P) :
    HasLocallyIntegrableVariation (fun t ω ↦ g (X t ω)) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hasLocallyIntegrableVariation_iff.1 hX
  refine hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [← stopIndicator_comp_stopIndicator]
  exact (hg.comp_hasIntegrableVariation (h n)).stopIndicator (τ n)

end Lipschitz

section Domination

variable [TopologicalSpace E] [WeakPseudoEMetricSpace E] [TopologicalSpace F]
  [WeakPseudoEMetricSpace F] {X : ι → Ω → E} {Y : ι → Ω → F}

/-- A process whose increments are at most those of a process of integrable variation has
integrable variation. -/
theorem HasIntegrableVariation.of_edist_le (hY : HasIntegrableVariation Y P)
    (h : ∀ ω s t, s ≤ t → edist (X s ω) (X t ω) ≤ edist (Y s ω) (Y t ω)) :
    HasIntegrableVariation X P where
  hasFiniteVariation := hY.hasFiniteVariation.of_edist_le h
  lintegral_eVariationOn_lt_top :=
    (lintegral_mono fun ω ↦ eVariationOn.le_of_edist_le fun s _ t _ ↦ h ω s t).trans_lt
      hY.lintegral_eVariationOn_lt_top

/-- A process whose increments are at most those of a process of locally integrable variation has
locally integrable variation. -/
theorem HasLocallyIntegrableVariation.of_edist_le [OrderBot ι] [OrderTopology ι] [Zero E] [Zero F]
    {𝓕 : Filtration ι mΩ} (hY : HasLocallyIntegrableVariation Y 𝓕 P)
    (h : ∀ ω s t, s ≤ t → edist (X s ω) (X t ω) ≤ edist (Y s ω) (Y t ω)) :
    HasLocallyIntegrableVariation X 𝓕 P := by
  obtain ⟨τ, hτ, hτY⟩ := hasLocallyIntegrableVariation_iff.1 hY
  refine hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦ (hτY n).of_edist_le fun ω s t hst ↦ ?_⟩
  simp only [stopIndicator_apply]
  split_ifs with hω
  · exact h ω _ _ <| WithTop.untopA_mono
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
      (min_le_min_right _ (WithTop.coe_le_coe.2 hst))
  · simp

end Domination

section Paths

variable [OrderBot ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ} [TopologicalSpace E]
  [WeakPseudoEMetricSpace E] [Zero E] {X : ι → Ω → E}

/-- Almost every path of a process of locally integrable variation is right-continuous. -/
theorem HasLocallyIntegrableVariation.ae_isRightContinuous
    (hX : HasLocallyIntegrableVariation X 𝓕 P) : ∀ᵐ ω ∂P, IsRightContinuous (X · ω) :=
  ((hasLocallyIntegrableVariation_def.1 hX).mono
    fun _ hY ↦ hY.hasFiniteVariation.isRightContinuous).ae_isRightContinuous

/-- A process of locally integrable variation whose paths are almost surely nondecreasing agrees
almost surely, at all times, with one whose paths are all nondecreasing and right-continuous, and
which has locally integrable variation too. -/
theorem HasLocallyIntegrableVariation.exists_monotone_ae_eq [Preorder E]
    (hX : HasLocallyIntegrableVariation X 𝓕 P) (hmono : ∀ᵐ ω ∂P, Monotone (X · ω)) :
    ∃ Y : ι → Ω → E, (∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) ∧ (∀ ω, Monotone (Y · ω)) ∧
      (∀ ω, IsRightContinuous (Y · ω)) ∧ HasLocallyIntegrableVariation Y 𝓕 P := by
  classical
  set G : Set Ω := {ω | Monotone (X · ω) ∧ IsRightContinuous (X · ω)}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := hmono.and hX.ae_isRightContinuous
  refine ⟨fun t ↦ G.indicator (X t), hG.mono fun ω hω t ↦ indicator_of_mem hω _, fun ω ↦ ?_,
    fun ω ↦ ?_, hX.of_edist_le fun ω s t _ ↦ by by_cases hω : ω ∈ G <;> simp [hω]⟩
  · by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using hω.1
    · simpa only [indicator_of_notMem hω] using monotone_const
  · by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using hω.2
    · simpa only [indicator_of_notMem hω] using continuous_const.isRightContinuous

end Paths

section Algebra

namespace HasIntegrableVariation

variable [PseudoEMetricSpace E] {X Y : ι → Ω → E}

/-- The sum of two processes of integrable variation has integrable variation, provided that the
total variation of the first one is almost everywhere measurable. -/
protected theorem add [Add E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E] [ContinuousAdd E]
    (hX : HasIntegrableVariation X P) (hY : HasIntegrableVariation Y P)
    (hXm : AEMeasurable (fun ω ↦ eVariationOn (X · ω) univ) P) :
    HasIntegrableVariation (X + Y) P where
  hasFiniteVariation := hX.hasFiniteVariation.add hY.hasFiniteVariation
  lintegral_eVariationOn_lt_top := calc
    ∫⁻ ω, eVariationOn ((X + Y) · ω) univ ∂P
      ≤ ∫⁻ ω, eVariationOn (X · ω) univ + eVariationOn (Y · ω) univ ∂P :=
        lintegral_mono fun _ ↦ eVariationOn.add_le
    _ = ∫⁻ ω, eVariationOn (X · ω) univ ∂P + ∫⁻ ω, eVariationOn (Y · ω) univ ∂P :=
        lintegral_add_left' hXm _
    _ < ∞ := ENNReal.add_lt_top.2
        ⟨hX.lintegral_eVariationOn_lt_top, hY.lintegral_eVariationOn_lt_top⟩

section AddGroup

variable [AddGroup E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E]

/-- The negation of a process of integrable variation has integrable variation. -/
protected theorem neg (hX : HasIntegrableVariation X P) : HasIntegrableVariation (-X) P :=
  isometry_neg.lipschitzWith.comp_hasIntegrableVariation hX

variable [ContinuousAdd E]

/-- The difference of two processes of integrable variation has integrable variation, provided that
the total variation of the first one is almost everywhere measurable. -/
protected theorem sub (hX : HasIntegrableVariation X P) (hY : HasIntegrableVariation Y P)
    (hXm : AEMeasurable (fun ω ↦ eVariationOn (X · ω) univ) P) :
    HasIntegrableVariation (X - Y) P :=
  sub_eq_add_neg X Y ▸ hX.add hY.neg hXm

/-- Subtracting a random variable `c`, constant in time, from a process of integrable variation
gives a process of integrable variation, without any measurability. With `c = X ⊥` this removes the
initial value. -/
theorem sub_const (hX : HasIntegrableVariation X P) (c : Ω → E) :
    HasIntegrableVariation (fun t ω ↦ X t ω - c ω) P where
  hasFiniteVariation := hX.hasFiniteVariation.sub_const c
  lintegral_eVariationOn_lt_top := by
    have h (ω : Ω) : eVariationOn (fun t ↦ X t ω - c ω) univ = eVariationOn (X · ω) univ :=
      eVariationOn.comp_eq_of_edist_eq (g := (· - c ω)) fun _ _ _ _ ↦ edist_sub_right _ _ _
    simpa only [h] using hX.lintegral_eVariationOn_lt_top

end AddGroup

end HasIntegrableVariation

namespace HasLocallyIntegrableVariation

variable [OrderBot ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ} [PseudoEMetricSpace E]
  {X Y : ι → Ω → E}

/-- The sum of two processes of locally integrable variation has locally integrable variation,
provided that the values of the first one are almost everywhere strongly measurable. -/
protected theorem add [SecondCountableTopology ι] [AddZeroClass E] [IsIsometricVAdd E E]
    [IsIsometricVAdd Eᵃᵒᵖ E] [ContinuousAdd E] (hX : HasLocallyIntegrableVariation X 𝓕 P)
    (hY : HasLocallyIntegrableVariation Y 𝓕 P) (hXm : ∀ t, AEStronglyMeasurable (X t) P) :
    HasLocallyIntegrableVariation (X + Y) 𝓕 P := by
  have hXc := hX.ae_isRightContinuous
  obtain ⟨τ, hτ, hτX⟩ := hasLocallyIntegrableVariation_iff.1 hX
  obtain ⟨σ, hσ, hσY⟩ := hasLocallyIntegrableVariation_iff.1 hY
  refine hasLocallyIntegrableVariation_iff.2 ⟨_, hτ.min hσ, fun n ↦ ?_⟩
  have h_stop := (hτ.min hσ).isStoppingTime n
  have h_stable {Z : ι → Ω → E} {ρ : Ω → WithTop ι} (hρ : min τ σ n ≤ ρ) :=
    (𝓕.isStable_hasIntegrableVariation P).stopIndicator_of_le (X := Z) h_stop hρ
  rw [stopIndicator_add]
  exact (h_stable (fun _ ↦ min_le_left _ _) (hτX n)).add
    (h_stable (fun _ ↦ min_le_right _ _) (hσY n))
    (aemeasurable_eVariationOn_of_ae_isRightContinuousOn
      (fun t _ ↦ aestronglyMeasurable_stopIndicator hXm hXc h_stop t)
      (hXc.mono fun _ hω ↦ hω.stopIndicator.isRightContinuousOn))

section AddGroup

variable [AddGroup E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E]

/-- The negation of a process of locally integrable variation has locally integrable variation. -/
protected theorem neg (hX : HasLocallyIntegrableVariation X 𝓕 P) :
    HasLocallyIntegrableVariation (-X) 𝓕 P :=
  isometry_neg.lipschitzWith.comp_hasLocallyIntegrableVariation hX

/-- The difference of two processes of locally integrable variation has locally integrable
variation, provided that the values of the first one are almost everywhere strongly measurable. -/
protected theorem sub [SecondCountableTopology ι] [ContinuousAdd E]
    (hX : HasLocallyIntegrableVariation X 𝓕 P) (hY : HasLocallyIntegrableVariation Y 𝓕 P)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P) : HasLocallyIntegrableVariation (X - Y) 𝓕 P :=
  sub_eq_add_neg X Y ▸ hX.add hY.neg hXm

/-- Subtracting a random variable `c`, constant in time, from a process of locally integrable
variation gives a process of locally integrable variation. With `c = X ⊥` this removes the initial
value. -/
theorem sub_const [ContinuousAdd E] (hX : HasLocallyIntegrableVariation X 𝓕 P) (c : Ω → E) :
    HasLocallyIntegrableVariation (fun t ω ↦ X t ω - c ω) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hasLocallyIntegrableVariation_iff.1 hX
  refine hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_comp₂ (τ n) X (fun _ ↦ c) (· - ·) (sub_zero 0), stopIndicator_const]
  exact (h n).sub_const _

end AddGroup

end HasLocallyIntegrableVariation

end Algebra

section SMul

variable {𝕜 : Type*} [PseudoMetricSpace 𝕜] [PseudoMetricSpace E] [Zero 𝕜] [Zero E] [SMul 𝕜 E]
  [IsBoundedSMul 𝕜 E] {X : ι → Ω → E}

/-- A scalar multiple of a process of integrable variation has integrable variation. -/
protected theorem HasIntegrableVariation.const_smul (hX : HasIntegrableVariation X P) (c : 𝕜) :
    HasIntegrableVariation (c • X) P :=
  (LipschitzWith.of_dist_le_mul (K := nnDist c 0) fun _ _ ↦
    dist_smul_pair c _ _).comp_hasIntegrableVariation hX

/-- A scalar multiple of a process of locally integrable variation has locally integrable
variation. -/
protected theorem HasLocallyIntegrableVariation.const_smul [OrderBot ι] [OrderTopology ι]
    {𝓕 : Filtration ι mΩ} (hX : HasLocallyIntegrableVariation X 𝓕 P) (c : 𝕜) :
    HasLocallyIntegrableVariation (c • X) 𝓕 P :=
  (LipschitzWith.of_dist_le_mul (K := nnDist c 0) fun _ _ ↦
    dist_smul_pair c _ _).comp_hasLocallyIntegrableVariation hX

end SMul

section ContinuousLinearMap

variable {𝕜 𝕜₂ : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
  [RingHomIsometric σ] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E]
  [NormedSpace 𝕜₂ F] {X : ι → Ω → E}

/-- The image of a process of integrable variation by a continuous linear map has integrable
variation. -/
theorem HasIntegrableVariation.continuousLinearMap_comp (hX : HasIntegrableVariation X P)
    (L : E →SL[σ] F) : HasIntegrableVariation (fun t ω ↦ L (X t ω)) P :=
  L.lipschitzWith.comp_hasIntegrableVariation hX

/-- The image of a process of locally integrable variation by a continuous linear map has locally
integrable variation. -/
theorem HasLocallyIntegrableVariation.continuousLinearMap_comp [OrderBot ι] [OrderTopology ι]
    {𝓕 : Filtration ι mΩ} (hX : HasLocallyIntegrableVariation X 𝓕 P) (L : E →SL[σ] F) :
    HasLocallyIntegrableVariation (fun t ω ↦ L (X t ω)) 𝓕 P :=
  L.lipschitzWith.comp_hasLocallyIntegrableVariation hX

end ContinuousLinearMap

/-! ### Integrability of the values -/

section Integrable

section Seminormed

variable [SeminormedAddCommGroup E] {X : ι → Ω → E}

/-- An increment of a process of integrable variation is integrable if it is almost everywhere
strongly measurable. The values themselves need be neither measurable nor integrable. -/
theorem HasIntegrableVariation.integrable_sub (hX : HasIntegrableVariation X P) {s t : ι}
    (h : AEStronglyMeasurable (X t - X s) P) : Integrable (X t - X s) P := by
  refine ⟨h, (lintegral_mono fun ω ↦ ?_).trans_lt hX.lintegral_eVariationOn_lt_top⟩
  rw [Pi.sub_apply, ← eDist_eq_eNorm_sub]
  exact eVariationOn.edist_le (X · ω) (mem_univ t) (mem_univ s)

/-- If a process of integrable variation is integrable at some time `s`, then it is integrable at
every time `t` at which it is almost everywhere strongly measurable. -/
theorem HasIntegrableVariation.integrable (hX : HasIntegrableVariation X P) {s t : ι}
    (hs : Integrable (X s) P) (ht : AEStronglyMeasurable (X t) P) : Integrable (X t) P := by
  simpa only [sub_add_cancel] using
    (hX.integrable_sub (ht.sub hs.aestronglyMeasurable)).add hs

end Seminormed

variable [NormedAddCommGroup E] {X : ι → Ω → E}

namespace HasLocallyIntegrableVariation

variable [OrderBot ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ}

/-- A process of locally integrable variation with an integrable initial value is locally integrable
at every time, if stopping it gives almost everywhere strongly measurable values. -/
private theorem locally_integrable_of_stopIndicator (hX : HasLocallyIntegrableVariation X 𝓕 P)
    (hXm : ∀ τ, IsStoppingTime 𝓕 τ → ∀ t, AEStronglyMeasurable (stopIndicator τ X t) P)
    (h_bot : Integrable (X ⊥) P) : Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 X P := by
  obtain ⟨τ, hτ, h⟩ := hasLocallyIntegrableVariation_iff.1 hX
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n t ↦
    (h n).integrable (s := ⊥) ?_ (hXm _ (hτ.isStoppingTime n) t)⟩
  rw [stopIndicator_bot]
  exact h_bot.indicator (𝓕.le ⊥ _ ((hτ.isStoppingTime n).measurableSet_gt ⊥))

/-- On a second-countable time set, a process of locally integrable variation whose values are
almost everywhere strongly measurable and whose initial value is integrable is locally integrable at
every time. The process need not be adapted. -/
theorem locally_integrable [SecondCountableTopology ι] (hX : HasLocallyIntegrableVariation X 𝓕 P)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P) (h_bot : Integrable (X ⊥) P) :
    Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 X P :=
  hX.locally_integrable_of_stopIndicator
    (fun _ hτ t ↦ aestronglyMeasurable_stopIndicator hXm hX.ae_isRightContinuous hτ t) h_bot

/-- A predictable process of locally integrable variation whose initial value is integrable is
locally integrable at every time. The time set need not be second-countable. -/
theorem locally_integrable_of_isStronglyPredictable (hX : HasLocallyIntegrableVariation X 𝓕 P)
    (hX_pred : IsStronglyPredictable 𝓕 X) (h_bot : Integrable (X ⊥) P) :
    Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 X P :=
  hX.locally_integrable_of_stopIndicator (fun _ hτ t ↦
    (((hX_pred.stopIndicator hτ).stronglyMeasurable_apply t).mono (𝓕.le t)).aestronglyMeasurable)
    h_bot

end HasLocallyIntegrableVariation

end Integrable

/-! ### Discrete time -/

section Discrete

variable [OrderBot ι] [OrderTopology ι] [SuccOrder ι] [LocallyFiniteOrder ι]
  [NormedAddCommGroup E] {X : ι → Ω → E}

/-- On a locally finite successor order such as `ℕ`, every process with integrable increments has
locally integrable variation. The process need not be adapted, and its values need not be
integrable. -/
theorem hasLocallyIntegrableVariation_of_integrable_succ_sub (𝓕 : Filtration ι mΩ)
    (hX : ∀ t, Integrable (X (Order.succ t) - X t) P) : HasLocallyIntegrableVariation X 𝓕 P := by
  refine (hasFiniteVariation_of_locallyFiniteOrder X)
    |>.hasLocallyIntegrableVariation_of_lintegral_eVariationOn_Iic_lt_top fun t ↦ ?_
  -- The variation up to `t` is the sum of the norms of the increments before `t`.
  have h_var (ω : Ω) : eVariationOn (X · ω) (Iic t) =
      ∑ s ∈ Finset.Ico ⊥ t, ‖(X (Order.succ s) - X s) ω‖ₑ := by
    simp only [← Icc_bot, eVariationOn.Icc_eq_sum_edist_succ, eDist_eq_eNorm_sub, Pi.sub_apply]
  simp only [h_var]
  rw [lintegral_finsetSum' _ fun s _ ↦ (hX s).aestronglyMeasurable.eNorm]
  exact ENNReal.sum_lt_top.2 fun s _ ↦ (hX s).hasFiniteIntegral

/-- On a locally finite successor order such as `ℕ`, every process which is integrable at every time
has locally integrable variation. The process need not be adapted. -/
theorem hasLocallyIntegrableVariation_of_integrable (𝓕 : Filtration ι mΩ)
    (hX : ∀ t, Integrable (X t) P) : HasLocallyIntegrableVariation X 𝓕 P :=
  hasLocallyIntegrableVariation_of_integrable_succ_sub 𝓕 fun t ↦ (hX (Order.succ t)).sub (hX t)

end Discrete

end TauCeti
