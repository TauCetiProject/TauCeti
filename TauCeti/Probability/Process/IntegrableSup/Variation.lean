/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Process.IntegrableVariation
import TauCeti.Probability.Process.FiniteVariation.Localization
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Topology.EMetricSpace.BoundedVariation.LeftApproximation

/-!
# Locally integrable variation and locally integrable supremum

Let `X` be a strongly adapted process of finite variation (`TauCeti.HasFiniteVariation`): its paths
are right-continuous and have locally bounded variation. Two integrability conditions can be put on
`X` along a localizing sequence: on the supremum of its norm up to each time
(`TauCeti.HasLocallyIntegrableSup`), or on the total variation of its paths, that is,
`Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P`. This file proves that the two are
equivalent, for a measure `P` which is σ-finite on the initial σ-algebra `𝓕 ⊥`, in particular for a
finite measure.

The variation controls the supremum because `‖X_t‖ ≤ ‖X_⊥‖ + Var(X)`. The initial value need not be
integrable, since it can be localized: stop at time `⊥` where `‖X_⊥‖ > n`, and outside an event of
`𝓕 ⊥` of finite measure. If the initial value is integrable, no condition on the measure is needed.

Conversely, let `σ` be the first time at which the variation of the path of `X` reaches a level `r`.
Strictly before `σ` the variation is less than `r`, and the increment of the path at `σ` is at most
twice the supremum of its norm. Hence, up to every time `t ≤ σ`,

  `Var_t(X) ≤ r + 2 sup_{s ≤ t} ‖X_s‖`.

For the levels `r = n` these times form a localizing sequence
(`MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_eVariationOn`), and the bound has
finite integral where the supremum has, once one also localizes on events of `𝓕 ⊥` of finite
measure.

Apart from σ-finiteness at time `⊥`, where it is assumed, the filtration is arbitrary. The time set
is a linear order with a least element and a second-countable order topology. It is conditionally
complete, except in the direction from the variation to the supremum. It can have gaps and a
greatest element. The processes take values in a normed group. In the direction from the variation
to the supremum, the open sets of times are measurable. The running supremum is then jointly
measurable because the paths are right-continuous.

## Main statements

* `TauCeti.HasLocallyIntegrableSup.locally_lintegral_eVariationOn_lt_top`: a locally integrable
  supremum gives a locally integrable variation.
* `TauCeti.HasStronglyMeasurableSupProcess.hasIntegrableSup_of_lintegral_eVariationOn_lt_top`: an
  initial value and a variation with finite integrals give an integrable supremum.
* `TauCeti.HasLocallyIntegrableVariation.hasLocallyIntegrableSup`: locally integrable variation
  (`TauCeti.HasLocallyIntegrableVariation`) and an integrable initial value give a locally
  integrable supremum.
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_iff_locally_lintegral_eVariationOn_lt_top`:
  locally integrable supremum and locally integrable variation are equivalent.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §3 and §4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.

## Provenance

That a locally integrable supremum gives a locally integrable variation is also formalized in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/Semimartingale/Special.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne,
declarations `eNorm_stopIndicator_leastGE_variationProcess_le` and
`HasLocallyIntegrableSup.hasLocallyIntegrableVariation`. No code was copied. The proof here stops
`X` itself at the levels of its variation, which avoids the diagonal extraction of localizing
sequences used there and the conditions on the filtration that it needs.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

variable {ι Ω E : Type*}

/-- A process with strongly measurable running supremum has integrable supremum as soon as the norm
of its initial value and its variation up to each time have finite integrals. -/
theorem TauCeti.HasStronglyMeasurableSupProcess.hasIntegrableSup_of_lintegral_eVariationOn_lt_top
    [LinearOrder ι] [OrderBot ι] [MeasurableSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] {X : ι → Ω → E} (hX : HasStronglyMeasurableSupProcess X)
    (h0 : HasFiniteIntegral (X ⊥) P) (hv : ∀ t, ∫⁻ ω, eVariationOn (X · ω) (Iic t) ∂P < ∞) :
    HasIntegrableSup X P := by
  refine .of_lintegral_biSup_lt_top hX fun t ↦ ?_
  calc ∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P
      ≤ ∫⁻ ω, ‖X ⊥ ω‖ₑ + eVariationOn (X · ω) (Iic t) ∂P := by
        refine lintegral_mono fun ω ↦ iSup₂_le fun s hs ↦ ?_
        calc ‖X s ω‖ₑ = ‖X ⊥ ω + (X s ω - X ⊥ ω)‖ₑ := by rw [add_sub_cancel]
          _ ≤ ‖X ⊥ ω‖ₑ + ‖X s ω - X ⊥ ω‖ₑ := eNorm_add_le _ _
          _ ≤ ‖X ⊥ ω‖ₑ + eVariationOn (X · ω) (Iic t) := by
            rw [← eDist_eq_eNorm_sub]
            gcongr
            exact eVariationOn.edist_le (X · ω) (mem_Iic.2 hs) (mem_Iic.2 bot_le)
    _ < ∞ := by
        have hm : Measurable fun ω ↦ ‖X ⊥ ω‖ₑ := by simpa using hX.measurable_biSup ⊥
        rw [lintegral_add_left hm]
        exact ENNReal.add_lt_top.2 ⟨h0, hv t⟩

/-- Let `X` be a strongly adapted process with right-continuous paths and an integrable initial
value. If `X` has locally integrable variation, then it has locally integrable supremum. No
condition on the measure or the filtration is needed. -/
theorem TauCeti.HasLocallyIntegrableVariation.hasLocallyIntegrableSup
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
    {P : Measure Ω} [NormedAddCommGroup E] {X : ι → Ω → E}
    (hv : HasLocallyIntegrableVariation X 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (h0 : Integrable (X ⊥) P) :
    HasLocallyIntegrableSup X 𝓕 P := by
  obtain ⟨τ, hτ, hvar⟩ := hasLocallyIntegrableVariation_iff.1 hv
  refine hasLocallyIntegrableSup_iff.2 (locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩)
  have hsup : HasStronglyMeasurableSupProcess (stopIndicator (τ n) X) :=
    hasStronglyMeasurableSupProcess_iff.2 <| (hX.stopIndicator hc
      (hτ.isStoppingTime n)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hc ω).stopIndicator
  refine hsup.hasIntegrableSup_of_lintegral_eVariationOn_lt_top ?_ fun t ↦
    (lintegral_mono fun ω ↦ eVariationOn.mono _ (subset_univ _)).trans_lt
      (hvar n).lintegral_eVariationOn_lt_top
  rw [stopIndicator_bot]
  exact h0.hasFiniteIntegral.mono (.of_forall fun ω ↦ norm_indicator_le_norm_self _ _)

namespace MeasureTheory.StronglyAdapted

/-- Let `X` be a strongly adapted process with right-continuous paths. If `X` has locally integrable
variation, then it has locally integrable supremum. The initial value `X ⊥` need not be integrable.
The measure need only be σ-finite on the initial σ-algebra, and no other condition on the filtration
is needed. -/
theorem hasLocallyIntegrableSup_of_locally_lintegral_eVariationOn_lt_top
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
    {P : Measure Ω} [SigmaFinite (P.trim (𝓕.le ⊥))] [NormedAddCommGroup E] {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsRightContinuous (X · ω))
    (hv : Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P) :
    HasLocallyIntegrableSup X 𝓕 P := by
  obtain ⟨τ, hτ, hvar⟩ := locally_iff_stopIndicator.1 hv
  -- Localize the initial value on the events `{‖X ⊥‖ ≤ n}`, cut to finite measure.
  let A (n : ℕ) : Set Ω := {ω | ‖X ⊥ ω‖ ≤ n} ∩ spanningSets (P.trim (𝓕.le ⊥)) n
  have hA (n : ℕ) : MeasurableSet[𝓕 ⊥] (A n) :=
    ((hX ⊥).norm.measurable measurableSet_Iic).inter (measurableSet_spanningSets _ n)
  have hPA (n : ℕ) : P (A n) < ∞ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_trim_lt_top (𝓕.le ⊥) P n)
  refine hasLocallyIntegrableSup_iff.2 (hτ.locally_of_indicator hA
    (fun m n hmn ω ⟨(hω : _ ≤ _), hωS⟩ ↦
      ⟨hω.trans (Nat.cast_le.2 hmn), monotone_spanningSets _ hmn hωS⟩)
    (.of_forall fun ω ↦ (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖X ⊥ ω‖).and
      (eventually_mem_spanningSets _ ω)) fun n ↦ ?_)
  set Y := stopIndicator (τ n) X
  have hYs : HasStronglyMeasurableSupProcess Y :=
    hasStronglyMeasurableSupProcess_iff.2 <| (hX.stopIndicator hc
      (hτ.isStoppingTime n)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hc ω).stopIndicator
  refine (hYs.indicator (𝓕.le ⊥ _ (hA n))).hasIntegrableSup_of_lintegral_eVariationOn_lt_top ?_ ?_
  · refine (lintegral_mono (g := (A n).indicator fun _ ↦ (n : ℝ≥0∞)) fun ω ↦ ?_).trans_lt ?_
    · by_cases hω : ω ∈ A n
      · rw [indicator_of_mem hω, indicator_of_mem hω, show Y ⊥ = _ from stopIndicator_bot _ _]
        refine (eNorm_indicator_le_eNorm_self _ _).trans ?_
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hω.1).trans_eq (ENNReal.ofReal_natCast n)
      · simp [indicator_of_notMem hω]
    · rw [lintegral_indicator_const (𝓕.le ⊥ _ (hA n))]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (hPA n)
  · refine fun t ↦ (lintegral_mono fun ω ↦ (eVariationOn.mono _ (subset_univ _)).trans ?_).trans_lt
      (hvar n)
    by_cases hω : ω ∈ A n
    · simp only [indicator_of_mem hω]
      rfl
    · simp only [indicator_of_notMem hω]
      exact (eVariationOn.constant_on (by simp)).trans_le zero_le

end MeasureTheory.StronglyAdapted

section FiniteVariation

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  [NormedAddCommGroup E] {X : ι → Ω → E}

/-- If a strongly adapted process of finite variation has locally integrable supremum, then it has
locally integrable variation. The measure need only be σ-finite on the initial σ-algebra, and no
other condition on the filtration is needed. -/
theorem TauCeti.HasLocallyIntegrableSup.locally_lintegral_eVariationOn_lt_top [MeasurableSpace ι]
    [SigmaFinite (P.trim (𝓕.le ⊥))] (hXs : HasLocallyIntegrableSup X 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hv : HasFiniteVariation X) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P := by
  obtain ⟨τ, hτ, hsup⟩ := locally_iff_stopIndicator.1 (hasLocallyIntegrableSup_iff.1 hXs)
  have hσ := hX.isLocalizingSequence_leastGE_eVariationOn hv P
  set σ : ℕ → Ω → WithTop ι := fun n ↦ leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) n
  -- Deterministic times `T n`, each of which cuts the times of `ι` at a time `w n`.
  obtain ⟨T, hTloc, hTw⟩ := exists_isLocalizingSequence_const 𝓕 P
  choose w hw using hTw
  refine ((hσ.min hTloc).min hτ).locally_lintegral_eVariationOn_lt_top_of_le
    (C := fun n ω ↦ 2 * ⨆ s ≤ w n, ‖stopIndicator (τ n) X s ω‖ₑ) ENNReal.natCast_ne_top
    (fun n ↦ ?_) fun n ↦ .of_forall fun ω ↦ ?_
  · rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top ((hsup n).lintegral_biSup_lt_top (w n))
  rw [Pi.inf_apply, ← stopIndicator_stopIndicator]
  refine (eVariationOn_stopIndicator_univ_le_biSup _ _ ω).trans (iSup₂_le fun t ht ↦ ?_)
  have htw : t ≤ w n := by
    have := hw n t
    rw [min_eq_left (ht.trans inf_le_right), WithTop.coe_inj] at this
    exact this ▸ min_le_left _ _
  refine (eVariationOn.Iic_le_add_two_mul_biSup_eNorm (r := n) fun s hs ↦ ?_).trans ?_
  · -- Before `σ n`, the variation of `X` is less than `n`, and that of the stopped process is not
    -- larger.
    refine (eVariationOn_stopIndicator_le _ _ ω (IsLowerSet.Iic s)).trans (le_of_lt ?_)
    exact not_le.1 (Function.notMem_of_lt_hittingAfter bot_le
      ((WithTop.coe_lt_coe.2 hs).trans_le (ht.trans inf_le_left)))
  · gcongr with s
    exact iSup_mono' fun hs ↦ ⟨hs.trans htw, le_rfl⟩

namespace MeasureTheory.StronglyAdapted

/-- **Locally integrable variation and locally integrable supremum.** A strongly adapted process
`X` of finite variation has locally integrable supremum if and only if it has locally integrable
variation. The measure need only be σ-finite on the initial σ-algebra, no other condition on the
filtration is needed, and the initial value `X ⊥` need not be integrable. -/
theorem hasLocallyIntegrableSup_iff_locally_lintegral_eVariationOn_lt_top
    [MeasurableSpace ι] [OpensMeasurableSpace ι] [SigmaFinite (P.trim (𝓕.le ⊥))]
    (hX : StronglyAdapted 𝓕 X) (hv : HasFiniteVariation X) :
    HasLocallyIntegrableSup X 𝓕 P ↔
      Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P :=
  ⟨fun h ↦ h.locally_lintegral_eVariationOn_lt_top hX hv,
    hX.hasLocallyIntegrableSup_of_locally_lintegral_eVariationOn_lt_top hv.isRightContinuous⟩

end MeasureTheory.StronglyAdapted

end FiniteVariation
