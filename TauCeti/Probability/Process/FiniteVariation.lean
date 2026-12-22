/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Probability.Process.LocalProperty
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Process.Progressive
import TauCeti.Topology.Order.Cadlag

/-!
# Processes of finite, integrable and locally integrable variation

This file defines the classes of processes of finite variation used in the theory of
semimartingales. For a filtration `𝓕` and a measure `P`, the usual classes are

* `𝒱`, the adapted processes of finite variation: `StronglyAdapted 𝓕 X ∧ HasFiniteVariation X`;
* `𝒜`, the adapted processes of integrable variation:
  `StronglyAdapted 𝓕 X ∧ HasIntegrableVariation X P`;
* `𝒜_loc`, the adapted processes of locally integrable variation:
  `StronglyAdapted 𝓕 X ∧ HasLocallyIntegrableVariation X 𝓕 P`.

Integrable variation bounds the expected total variation over the whole time set, not over each
`[⊥, t]`. A process with integrable variation on each `[⊥, t]` has locally integrable variation
(`ProbabilityTheory.HasFiniteVariation.hasLocallyIntegrableVariation_of_lintegral_Iic_lt_top`).

## Main definitions

* `ProbabilityTheory.HasFiniteVariation X`: every path of `X` is right-continuous and has locally
  bounded variation.
* `ProbabilityTheory.HasIntegrableVariation X P`: `X` has finite variation and its total variation
  has finite expectation.
* `ProbabilityTheory.HasLocallyIntegrableVariation X 𝓕 P`: `X` has integrable variation locally.

## Main statements

* `MeasureTheory.eVariationOn_stopIndicator`: the variation of `1_{τ > ⊥} X^τ` on an initial
  segment is the variation of `X` on the part of that segment before `τ`.
* `ProbabilityTheory.isStable_hasFiniteVariation`,
  `ProbabilityTheory.isStable_hasIntegrableVariation`,
  `ProbabilityTheory.isStable_hasLocallyIntegrableVariation` and
  `ProbabilityTheory.isStable_stronglyAdapted_hasFiniteVariation`: stability under stopping.
* `ProbabilityTheory.HasFiniteVariation.isCadlag`: a process of finite variation with values in a
  complete space is càdlàg.
* `ProbabilityTheory.hasFiniteVariation_of_monotone` and
  `ProbabilityTheory.hasFiniteVariation_of_locallyFiniteOrder`: right-continuous increasing
  processes, and all processes indexed by a locally finite order such as `ℕ`, have finite variation.
* `LipschitzWith.comp_hasFiniteVariation` and its analogues for the two other classes: images by
  Lipschitz maps, from which follow negation, scalar multiples and continuous linear maps.

## Implementation notes

The lower Lebesgue integral is additive only when one of the two functions is measurable, so the
sum of two processes of integrable variation is treated under the assumption that the total
variation of one of them is almost everywhere measurable. For continuous paths this is
`Measurable.eVariationOn`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §15.1 and §23.2.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, §I.3a.

## Provenance

The definitions and several statements and proofs are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, file
`BrownianMotion/FiniteVariation/Process.lean` by Rémy Degenne.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E] [Zero E]

/-- The variation on an initial segment `s` of a path of `stopIndicator τ X` is the variation of the
path of `X` on the times of `s` which are at most `τ`. -/
theorem eVariationOn_stopIndicator (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω) {s : Set ι}
    (hs : IsLowerSet s) :
    eVariationOn (stopIndicator τ X · ω) s =
      eVariationOn (X · ω) (s ∩ {t | (t : WithTop ι) ≤ τ ω}) := by
  rcases stopIndicator_path_cases τ X ω with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨a, h, hp⟩ <;> rw [hp, h]
  · rw [eVariationOn.subsingleton _ (s := s ∩ _), eVariationOn.constant_on]
    · exact subsingleton_singleton.anti (image_subset_iff.2 fun _ _ ↦ rfl)
    · exact subsingleton_singleton.anti fun t ht ↦ (by simpa using ht.2 : t = ⊥)
  · simp
  · have himage : (min · a) '' s = s ∩ {t | (t : WithTop ι) ≤ a} := by
      ext t
      simp only [mem_image, mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe]
      exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ ⟨hs (min_le_left u a) hu, min_le_right u a⟩,
        fun ⟨ht, hta⟩ ↦ ⟨t, ht, min_eq_left hta⟩⟩
    rw [← himage]
    exact eVariationOn.comp_eq_of_monotoneOn (X · ω) (min · a)
      fun _ _ _ _ h ↦ min_le_min_right a h

/-- The variation of a path of `stopIndicator τ X` is at most the total variation of the path of
`X`. -/
theorem eVariationOn_stopIndicator_le (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω) (s : Set ι) :
    eVariationOn (stopIndicator τ X · ω) s ≤ eVariationOn (X · ω) univ :=
  (eVariationOn.mono _ (subset_univ s)).trans <|
    (eVariationOn_stopIndicator τ X ω isLowerSet_univ).trans_le
      (eVariationOn.mono _ (subset_univ _))

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  [TopologicalSpace ι]

section Defs

variable [TopologicalSpace E] [WeakPseudoEMetricSpace E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}

/-- A process has finite variation if all its paths are right-continuous and have locally bounded
variation. Together with adaptedness, this defines the class `𝒱`. -/
structure HasFiniteVariation (X : ι → Ω → E) : Prop where
  /-- Every path is right-continuous. -/
  isRightContinuous : ∀ ω, IsRightContinuous (X · ω)
  /-- Every path has bounded variation on every `[a, b]`. -/
  locallyBoundedVariationOn : ∀ ω, LocallyBoundedVariationOn (X · ω) univ

/-- A process has integrable variation if it has finite variation and the expectation of its total
variation over the whole time set is finite. Together with adaptedness, this defines the class
`𝒜`. -/
structure HasIntegrableVariation (X : ι → Ω → E) (P : Measure Ω := by volume_tac) : Prop where
  /-- A process of integrable variation has finite variation. -/
  hasFiniteVariation : HasFiniteVariation X
  /-- The expectation of the total variation is finite. -/
  lintegral_eVariationOn_lt_top : ∫⁻ ω, eVariationOn (X · ω) univ ∂P < ∞

/-- A process has locally integrable variation if it has integrable variation locally, in the
sense of `ProbabilityTheory.Locally`. Together with adaptedness, this defines the class
`𝒜_loc`. -/
def HasLocallyIntegrableVariation [OrderBot ι] [OrderTopology ι] [Zero E] (X : ι → Ω → E)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) : Prop :=
  Locally (HasIntegrableVariation · P) 𝓕 X P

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

/-- The paths of a process of finite variation have bounded variation on every `(-∞, t]`, when the
time set has a least element. -/
theorem HasFiniteVariation.boundedVariationOn_Iic [OrderBot ι] (hX : HasFiniteVariation X) (ω : Ω)
    (t : ι) : BoundedVariationOn (X · ω) (Iic t) := by
  simpa [Icc_bot] using hX.locallyBoundedVariationOn ω ⊥ t (mem_univ _) (mem_univ _)

/-- A process constant in time has integrable variation, whatever its integrability. -/
theorem hasIntegrableVariation_const_fun (f : Ω → E) :
    HasIntegrableVariation (fun _ ↦ f : ι → Ω → E) P := by
  have h (ω : Ω) (s : Set ι) : eVariationOn (fun _ ↦ f ω) s = 0 :=
    eVariationOn.constant_on fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ hx.symm.trans hy
  exact ⟨⟨fun _ ↦ .const, fun ω _ _ _ _ ↦ by simp [BoundedVariationOn, h]⟩, by simp [h]⟩

/-- A process constant in time has finite variation. -/
theorem hasFiniteVariation_const_fun (f : Ω → E) : HasFiniteVariation (fun _ ↦ f : ι → Ω → E) :=
  (hasIntegrableVariation_const_fun (mΩ := ⊤) (P := 0) f).hasFiniteVariation

/-- A constant process has finite variation. -/
theorem hasFiniteVariation_const (c : E) : HasFiniteVariation (fun _ _ ↦ c : ι → Ω → E) :=
  hasFiniteVariation_const_fun _

/-- A process constant in time has locally integrable variation. -/
theorem hasLocallyIntegrableVariation_const_fun [OrderBot ι] [OrderTopology ι] [Zero E]
    (f : Ω → E) : HasLocallyIntegrableVariation (fun _ ↦ f : ι → Ω → E) 𝓕 P :=
  (hasIntegrableVariation_const_fun f).hasLocallyIntegrableVariation

/-- The zero process has locally integrable variation. -/
theorem hasLocallyIntegrableVariation_zero [OrderBot ι] [OrderTopology ι] [Zero E] :
    HasLocallyIntegrableVariation (0 : ι → Ω → E) 𝓕 P :=
  hasLocallyIntegrableVariation_const_fun 0

/-- A real process with right-continuous increasing paths has finite variation. -/
theorem hasFiniteVariation_of_monotone {X : ι → Ω → ℝ} (hc : ∀ ω, IsRightContinuous (X · ω))
    (hmono : ∀ ω, Monotone (X · ω)) : HasFiniteVariation X where
  isRightContinuous := hc
  locallyBoundedVariationOn ω := ((hmono ω).monotoneOn univ).locallyBoundedVariationOn

end Defs

/-- On a locally finite time set with its order topology, such as `ℕ`, every process has finite
variation. -/
theorem hasFiniteVariation_of_locallyFiniteOrder [OrderTopology ι] [LocallyFiniteOrder ι]
    [PseudoMetricSpace E] (X : ι → Ω → E) : HasFiniteVariation X where
  isRightContinuous _ := (TauCeti.isCadlag_of_locallyFiniteOrder _).isRightContinuous
  locallyBoundedVariationOn _ a b _ _ :=
    have : Finite (univ ∩ Icc a b : Set ι) := ((finite_Icc a b).inter_of_right univ).to_subtype
    .of_finite _ _

/-- A process of finite variation with values in a complete space is càdlàg. -/
theorem HasFiniteVariation.isCadlag [OrderTopology ι] [PseudoEMetricSpace E] [CompleteSpace E]
    {X : ι → Ω → E} (hX : HasFiniteVariation X) (ω : Ω) : IsCadlag (X · ω) where
  isRightContinuous := hX.isRightContinuous ω
  tendsto_nhdsLT t := by
    rcases (Iio t).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact ⟨X t ω, by simp [h]⟩
    · obtain ⟨l, hl⟩ := (hX.locallyBoundedVariationOn ω a t (mem_univ _)
        (mem_univ _)).exists_tendsto_left t
      refine ⟨l, ?_⟩
      rwa [univ_inter, show Icc a t ∩ Iio t = Ico a t by grind, nhdsWithin_Ico_eq_nhdsLT ha] at hl

section Stopping

variable [OrderBot ι] [OrderTopology ι] [TopologicalSpace E] [WeakPseudoEMetricSpace E] [Zero E]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}

/-- Stopping a process of finite variation at a random time, which need not be a stopping time,
gives a process of finite variation. -/
theorem HasFiniteVariation.stopIndicator (hX : HasFiniteVariation X) (τ : Ω → WithTop ι) :
    HasFiniteVariation (stopIndicator τ X) where
  isRightContinuous ω := by
    rcases stopIndicator_path_cases τ X ω with ⟨-, h⟩ | ⟨-, h⟩ | ⟨a, -, h⟩ <;> rw [h]
    · exact .const
    · exact hX.isRightContinuous ω
    · exact (hX.isRightContinuous ω).comp_monotone (fun _ _ h ↦ min_le_min_right a h)
        (continuous_id.min continuous_const).isRightContinuous
  locallyBoundedVariationOn ω a b _ _ := by
    have h : BoundedVariationOn (MeasureTheory.stopIndicator τ X · ω) (Iic b) := by
      rw [BoundedVariationOn, eVariationOn_stopIndicator τ X ω (IsLowerSet.Iic b)]
      exact (hX.boundedVariationOn_Iic ω b).mono inter_subset_left
    exact h.mono fun _ ht ↦ ht.2.2

/-- The class of processes of finite variation is stable under stopping. -/
theorem isStable_hasFiniteVariation : IsStable 𝓕 (HasFiniteVariation (E := E) (ι := ι) (Ω := Ω)) :=
  isStable_iff_stopIndicator.2 fun _ hX τ _ ↦ hX.stopIndicator τ

/-- For a process of finite variation, the process stopped at `τ` has integrable variation iff the
variation of the process up to `τ` has finite expectation. -/
theorem HasFiniteVariation.hasIntegrableVariation_stopIndicator_iff (hX : HasFiniteVariation X)
    (τ : Ω → WithTop ι) :
    HasIntegrableVariation (MeasureTheory.stopIndicator τ X) P ↔
      ∫⁻ ω, eVariationOn (X · ω) {t | (t : WithTop ι) ≤ τ ω} ∂P < ∞ := by
  have h (ω : Ω) := eVariationOn_stopIndicator τ X ω isLowerSet_univ
  simp only [univ_inter] at h
  simp_rw [← h]
  exact ⟨fun hτ ↦ hτ.lintegral_eVariationOn_lt_top, fun hτ ↦ ⟨hX.stopIndicator τ, hτ⟩⟩

/-- Stopping a process of integrable variation at a random time, which need not be a stopping time,
gives a process of integrable variation. -/
theorem HasIntegrableVariation.stopIndicator (hX : HasIntegrableVariation X P)
    (τ : Ω → WithTop ι) : HasIntegrableVariation (stopIndicator τ X) P where
  hasFiniteVariation := hX.hasFiniteVariation.stopIndicator τ
  lintegral_eVariationOn_lt_top :=
    (lintegral_mono fun ω ↦ eVariationOn_stopIndicator_le τ X ω univ).trans_lt
      hX.lintegral_eVariationOn_lt_top

/-- The class of processes of integrable variation is stable under stopping. -/
theorem isStable_hasIntegrableVariation :
    IsStable 𝓕 (HasIntegrableVariation (E := E) (ι := ι) (Ω := Ω) · P) :=
  isStable_iff_stopIndicator.2 fun _ hX τ _ ↦ hX.stopIndicator τ

/-- The class of processes of locally integrable variation is stable under stopping. -/
theorem isStable_hasLocallyIntegrableVariation :
    IsStable 𝓕 (HasLocallyIntegrableVariation (E := E) (ι := ι) (Ω := Ω) · 𝓕 P) :=
  isStable_hasIntegrableVariation.locally

/-- If the variation of a process of finite variation on every `[⊥, t]` has finite expectation, then
the process has locally integrable variation: deterministic times localize it. -/
theorem HasFiniteVariation.hasLocallyIntegrableVariation_of_lintegral_Iic_lt_top
    [(atTop : Filter ι).IsCountablyGenerated] (hX : HasFiniteVariation X)
    (h : ∀ t, ∫⁻ ω, eVariationOn (X · ω) (Iic t) ∂P < ∞) :
    HasLocallyIntegrableVariation X 𝓕 P := by
  by_cases hmax : ∃ m : ι, IsMax m
  · obtain ⟨m, hm⟩ := hmax
    refine HasIntegrableVariation.hasLocallyIntegrableVariation ⟨hX, ?_⟩
    simpa [hm.isTop.Iic_eq] using h m
  · have : NoMaxOrder ι := ⟨fun a ↦ not_isMax_iff.1 fun ha ↦ hmax ⟨a, ha⟩⟩
    obtain ⟨T, hTmono, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    refine hasLocallyIntegrableVariation_iff.2 ⟨fun n _ ↦ T n,
      ⟨⟨fun n ↦ isStoppingTime_const 𝓕 (T n), .of_forall fun _ ↦ WithTop.tendsto_coe_atTop.comp hT⟩,
        .of_forall fun _ _ _ hmn ↦ WithTop.coe_le_coe.2 (hTmono hmn)⟩, fun n ↦ ?_⟩
    simpa [hX.hasIntegrableVariation_stopIndicator_iff, Iic_def] using h (T n)

end Stopping

/-- The class `𝒱` of adapted processes of finite variation is stable under stopping. -/
theorem isStable_stronglyAdapted_hasFiniteVariation [OrderBot ι] [OrderTopology ι]
    [SecondCountableTopology ι] [PseudoEMetricSpace E] [Zero E] {𝓕 : Filtration ι mΩ} :
    IsStable 𝓕 (fun X : ι → Ω → E ↦ StronglyAdapted 𝓕 X ∧ HasFiniteVariation X) := by
  let : MeasurableSpace ι := borel ι
  have : BorelSpace ι := ⟨rfl⟩
  exact fun X hX τ hτ ↦ ⟨(𝓕.isStable_isStronglyProgressive X
    (hX.1.isStronglyProgressive_of_isRightContinuous hX.2.isRightContinuous) τ hτ).stronglyAdapted,
    isStable_hasFiniteVariation X hX.2 τ hτ⟩

end ProbabilityTheory

section Lipschitz

open ProbabilityTheory

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  [TopologicalSpace ι] [PseudoEMetricSpace E] [PseudoEMetricSpace F] {X : ι → Ω → E} {g : E → F}
  {C : ℝ≥0}

namespace LipschitzWith

/-- The image of a process of finite variation by a Lipschitz map has finite variation. -/
theorem comp_hasFiniteVariation (hg : LipschitzWith C g) (hX : HasFiniteVariation X) :
    HasFiniteVariation (fun t ω ↦ g (X t ω)) where
  isRightContinuous ω := (hX.isRightContinuous ω).continuous_comp hg.continuous
  locallyBoundedVariationOn ω :=
    hg.comp_locallyBoundedVariationOn (hX.locallyBoundedVariationOn ω)

/-- The image of a process of integrable variation by a Lipschitz map has integrable variation. -/
theorem comp_hasIntegrableVariation (hg : LipschitzWith C g) (hX : HasIntegrableVariation X P) :
    HasIntegrableVariation (fun t ω ↦ g (X t ω)) P where
  hasFiniteVariation := hg.comp_hasFiniteVariation hX.hasFiniteVariation
  lintegral_eVariationOn_lt_top := calc
    ∫⁻ ω, eVariationOn (fun t ↦ g (X t ω)) univ ∂P
      ≤ ∫⁻ ω, C * eVariationOn (X · ω) univ ∂P := lintegral_mono fun _ ↦
        hg.lipschitzOnWith.comp_eVariationOn_le (t := univ) (mapsTo_univ _ _)
    _ = C * ∫⁻ ω, eVariationOn (X · ω) univ ∂P := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hX.lintegral_eVariationOn_lt_top

/-- The image of a process of locally integrable variation by a Lipschitz map sending `0` to `0`
has locally integrable variation. -/
theorem comp_hasLocallyIntegrableVariation [OrderBot ι] [OrderTopology ι] [Zero E] [Zero F]
    {𝓕 : Filtration ι mΩ} (hg : LipschitzWith C g) (hg0 : g 0 = 0)
    (hX : HasLocallyIntegrableVariation X 𝓕 P) :
    HasLocallyIntegrableVariation (fun t ω ↦ g (X t ω)) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hasLocallyIntegrableVariation_iff.1 hX
  refine hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_comp _ _ g hg0]
  exact hg.comp_hasIntegrableVariation (h n)

end LipschitzWith

end Lipschitz

namespace ProbabilityTheory

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  [TopologicalSpace ι]

section Algebra

variable [SeminormedAddCommGroup E] {X Y : ι → Ω → E}

namespace HasFiniteVariation

/-- The sum of two processes of finite variation has finite variation. -/
protected theorem add (hX : HasFiniteVariation X) (hY : HasFiniteVariation Y) :
    HasFiniteVariation (X + Y) where
  isRightContinuous ω := (hX.isRightContinuous ω).add (hY.isRightContinuous ω)
  locallyBoundedVariationOn ω :=
    (hX.locallyBoundedVariationOn ω).add (hY.locallyBoundedVariationOn ω)

/-- The opposite of a process of finite variation has finite variation. -/
protected theorem neg (hX : HasFiniteVariation X) : HasFiniteVariation (-X) :=
  LipschitzWith.id.neg.comp_hasFiniteVariation hX

/-- The difference of two processes of finite variation has finite variation. -/
protected theorem sub (hX : HasFiniteVariation X) (hY : HasFiniteVariation Y) :
    HasFiniteVariation (X - Y) :=
  sub_eq_add_neg X Y ▸ hX.add hY.neg

/-- A scalar multiple of a process of finite variation has finite variation. -/
protected theorem const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hX : HasFiniteVariation X) (c : 𝕜) : HasFiniteVariation (c • X) :=
  (lipschitzWith_smul c).comp_hasFiniteVariation hX

/-- A process of finite variation, minus its initial value, has finite variation. -/
theorem sub_bot [OrderBot ι] (hX : HasFiniteVariation X) :
    HasFiniteVariation (X - fun _ ↦ X ⊥) :=
  hX.sub (hasFiniteVariation_const_fun _)

end HasFiniteVariation

namespace HasIntegrableVariation

/-- The sum of two processes of integrable variation has integrable variation, provided that the
total variation of one of them is almost everywhere measurable. -/
protected theorem add (hX : HasIntegrableVariation X P) (hY : HasIntegrableVariation Y P)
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

/-- The opposite of a process of integrable variation has integrable variation. -/
protected theorem neg (hX : HasIntegrableVariation X P) : HasIntegrableVariation (-X) P :=
  LipschitzWith.id.neg.comp_hasIntegrableVariation hX

/-- The difference of two processes of integrable variation has integrable variation, provided that
the total variation of the first one is almost everywhere measurable. -/
protected theorem sub (hX : HasIntegrableVariation X P) (hY : HasIntegrableVariation Y P)
    (hXm : AEMeasurable (fun ω ↦ eVariationOn (X · ω) univ) P) :
    HasIntegrableVariation (X - Y) P :=
  sub_eq_add_neg X Y ▸ hX.add hY.neg hXm

/-- A scalar multiple of a process of integrable variation has integrable variation. -/
protected theorem const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hX : HasIntegrableVariation X P) (c : 𝕜) : HasIntegrableVariation (c • X) P :=
  (lipschitzWith_smul c).comp_hasIntegrableVariation hX

/-- Subtracting a process constant in time preserves integrable variation, without any
measurability. -/
theorem sub_const_fun (hX : HasIntegrableVariation X P) (f : Ω → E) :
    HasIntegrableVariation (X - fun _ ↦ f) P where
  hasFiniteVariation := hX.hasFiniteVariation.sub (hasFiniteVariation_const_fun f)
  lintegral_eVariationOn_lt_top := by
    have h (ω : Ω) : eVariationOn (fun t ↦ X t ω - f ω) univ = eVariationOn (X · ω) univ :=
      eVariationOn.comp_eq_of_edist_eq (g := (· - f ω)) fun _ _ _ _ ↦ edist_sub_right _ _ _
    simpa only [Pi.sub_apply, h] using hX.lintegral_eVariationOn_lt_top

/-- A process of integrable variation, minus its initial value, has integrable variation. -/
theorem sub_bot [OrderBot ι] (hX : HasIntegrableVariation X P) :
    HasIntegrableVariation (X - fun _ ↦ X ⊥) P :=
  hX.sub_const_fun _

end HasIntegrableVariation

namespace HasLocallyIntegrableVariation

variable [OrderBot ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ}

/-- The opposite of a process of locally integrable variation has locally integrable variation. -/
protected theorem neg (hX : HasLocallyIntegrableVariation X 𝓕 P) :
    HasLocallyIntegrableVariation (-X) 𝓕 P :=
  LipschitzWith.id.neg.comp_hasLocallyIntegrableVariation neg_zero hX

/-- A scalar multiple of a process of locally integrable variation has locally integrable
variation. -/
protected theorem const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hX : HasLocallyIntegrableVariation X 𝓕 P) (c : 𝕜) :
    HasLocallyIntegrableVariation (c • X) 𝓕 P :=
  (lipschitzWith_smul c).comp_hasLocallyIntegrableVariation (smul_zero c) hX

/-- Subtracting a process constant in time preserves locally integrable variation. -/
theorem sub_const_fun (hX : HasLocallyIntegrableVariation X 𝓕 P) (f : Ω → E) :
    HasLocallyIntegrableVariation (X - fun _ ↦ f) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hasLocallyIntegrableVariation_iff.1 hX
  refine hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_sub, stopIndicator_const]
  exact (h n).sub_const_fun _

/-- A process of locally integrable variation, minus its initial value, has locally integrable
variation. -/
theorem sub_bot (hX : HasLocallyIntegrableVariation X 𝓕 P) :
    HasLocallyIntegrableVariation (X - fun _ ↦ X ⊥) 𝓕 P :=
  hX.sub_const_fun _

end HasLocallyIntegrableVariation

end Algebra

section ContinuousLinearMap

variable {𝕜 𝕜₂ : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
  [RingHomIsometric σ] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E]
  [NormedSpace 𝕜₂ F] {X : ι → Ω → E}

/-- The image of a process of finite variation by a continuous linear map has finite variation. -/
theorem HasFiniteVariation.continuousLinearMap_comp (hX : HasFiniteVariation X)
    (L : E →SL[σ] F) : HasFiniteVariation (fun t ω ↦ L (X t ω)) :=
  L.lipschitzWith.comp_hasFiniteVariation hX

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
  L.lipschitzWith.comp_hasLocallyIntegrableVariation (map_zero L) hX

end ContinuousLinearMap

end ProbabilityTheory
