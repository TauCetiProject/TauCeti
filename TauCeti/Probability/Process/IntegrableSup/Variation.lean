/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Probability.Martingale.BorelCantelli
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Process.LevelLocalizer
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Probability.Process.Variation
import TauCeti.Topology.EMetricSpace.BoundedVariation.LeftApproximation
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous

/-!
# Locally integrable variation and locally integrable supremum

Let `X` be a strongly adapted process whose paths are right-continuous and have locally bounded
variation. Two integrability conditions can be put on `X` along a localizing sequence: on the
supremum of its norm up to each time (`TauCeti.HasLocallyIntegrableSup`), or on the total variation
of its paths, that is, `Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P`. This file
proves, for a finite measure `P`, that the two are equivalent.

The variation controls the supremum because `‖X_t‖ ≤ ‖X_⊥‖ + Var(X)`. The initial value need not be
integrable, since it can be localized: stop at time `⊥` where `‖X_⊥‖ > n`.

Conversely, let `σ` be the first time at which the variation of the path of `X` reaches a level `r`.
Strictly before `σ` the variation is less than `r`, and the increment of the path at `σ` is at most
twice the supremum of its norm. Hence, up to every time `t ≤ σ`,

  `Var_t(X) ≤ r + 2 sup_{s ≤ t} ‖X_s‖`.

For the levels `r = n` these times form a localizing sequence, as the variation is finite at every
time, and the bound is integrable where the supremum is.

The increment at `σ` can also be bounded by the jump of the path at `σ`. So if the jumps of `X` are
bounded by one integrable random variable, for instance by a constant, then `X` has locally
integrable variation without any assumption on its supremum.

The filtration is arbitrary. The time set is a linear order with a least element and a
second-countable order topology. It is conditionally complete, except in the direction from the
variation to the supremum. It can have gaps and a greatest element. At a time which has a
predecessor, the jump is the increment from the predecessor. The processes take values in a normed
group, which is assumed to be complete only in the criterion on the jumps, where completeness gives
the left limits. In the direction from the variation to the supremum, the open sets of times are
measurable. The running supremum is then jointly measurable because the paths are right-continuous.

## Main statements

* `MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_eVariationOn`: the first times at
  which the variation reaches the levels `n` form a localizing sequence.
* `TauCeti.HasLocallyIntegrableSup.locally_lintegral_eVariationOn_lt_top`: a locally integrable
  supremum gives a locally integrable variation.
* `MeasureTheory.StronglyAdapted.locally_lintegral_eVariationOn_lt_top_of_jump_le`: jumps bounded by
  an integrable random variable give a locally integrable variation.
* `TauCeti.HasStronglyMeasurableSupProcess.hasIntegrableSup_of_lintegral_eVariationOn_lt_top`: an
  initial value and a variation with finite integrals give an integrable supremum.
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_iff_locally_lintegral_eVariationOn_lt_top`:
  locally integrable supremum and locally integrable variation are equivalent.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §3 and §4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.

## Provenance

That a locally integrable supremum or bounded jumps give a locally integrable variation is also
formalized in brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/Semimartingale/Special.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne,
declarations `eNorm_stopIndicator_leastGE_variationProcess_le`,
`HasLocallyIntegrableSup.hasLocallyIntegrableVariation` and
`HasFiniteVariation.hasLocallyIntegrableVariation_of_jump_le`. No code was copied. The proofs here
stop `X` itself at the levels of its variation, which avoids the diagonal extraction of localizing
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

namespace MeasureTheory.StronglyAdapted

/-- Let `X` be a strongly adapted process with right-continuous paths. If `X` has locally integrable
variation, then it has locally integrable supremum. The initial value `X ⊥` need not be integrable.
No condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_of_locally_lintegral_eVariationOn_lt_top
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsRightContinuous (X · ω))
    (hv : Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P) :
    HasLocallyIntegrableSup X 𝓕 P := by
  obtain ⟨τ, hτ, hvar⟩ := locally_iff_stopIndicator.1 hv
  -- Localize the initial value on the events `{‖X ⊥‖ ≤ n}`.
  have hA (n : ℕ) : MeasurableSet[𝓕 ⊥] {ω | ‖X ⊥ ω‖ ≤ n} :=
    (hX ⊥).norm.measurable measurableSet_Iic
  refine hasLocallyIntegrableSup_iff.2 (hτ.locally_of_indicator hA
    (fun m n hmn ω (hω : _ ≤ _) ↦ hω.trans (Nat.cast_le.2 hmn))
    (.of_forall fun ω ↦ tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖X ⊥ ω‖) fun n ↦ ?_)
  set Y := stopIndicator (τ n) X
  have hYs : HasStronglyMeasurableSupProcess Y :=
    hasStronglyMeasurableSupProcess_iff.2 <| (hX.stopIndicator hc
      (hτ.isStoppingTime n)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hc ω).stopIndicator
  refine (hYs.indicator (𝓕.le ⊥ _ (hA n))).hasIntegrableSup_of_lintegral_eVariationOn_lt_top ?_ ?_
  · refine .of_bounded (C := n) (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ {ω | ‖X ⊥ ω‖ ≤ n}
    · rw [indicator_of_mem hω, show Y ⊥ = _ from stopIndicator_bot _ _]
      exact (norm_indicator_le_norm_self _ _).trans hω
    · simp [indicator_of_notMem hω]
  · refine fun t ↦ (lintegral_mono fun ω ↦ (eVariationOn.mono _ (subset_univ _)).trans ?_).trans_lt
      (hvar n)
    by_cases hω : ω ∈ {ω | ‖X ⊥ ω‖ ≤ n}
    · simp only [indicator_of_mem hω]
      rfl
    · simp only [indicator_of_notMem hω]
      exact (eVariationOn.constant_on (by simp)).trans_le zero_le

end MeasureTheory.StronglyAdapted

section Localization

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {P : Measure Ω}

/-- For a strongly adapted process whose paths are right-continuous and have locally bounded
variation, the first times at which the variation of the path reaches the levels `n` form a
localizing sequence. No condition on the filtration is needed. -/
theorem MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_eVariationOn
    [PseudoEMetricSpace E] {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ)
    (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (fun n : ℕ ↦ leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) n) P := by
  have heq (t : ι) (ω : Ω) : eVariationOn (X · ω) (Iic t) =
      ENNReal.ofReal (TauCeti.variationProcess X ⊥ t ω) := by
    simpa [Icc_bot] using (hv ω).eVariationOn_Icc_eq_ofReal_variationProcess_sub ⊥ ⊥ t
  refine Adapted.isLocalizingSequence_hittingAfter_Ici
    (A := fun t ω ↦ eVariationOn (X · ω) (Iic t)) (fun t ↦ ?_) (fun ω s ↦ ?_)
    (fun ω s t hst ↦ eVariationOn.mono _ (Iic_subset_Iic.2 hst)) P
    (.of_forall fun ω t ↦ (heq t ω).trans_ne ENNReal.ofReal_ne_top) ENNReal.tendsto_nat_nhds_top
    Nat.mono_cast ⊥
  · simpa only [Icc_bot] using
      (hX.eVariationOn_Icc (a := ⊥) (fun ω ↦ (hc ω).isRightContinuousOn) t).measurable
  · simp only [heq]
    exact (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (isRightContinuous_iff_continuousWithinAt_Ici.1
        ((hv ω).isRightContinuous_variationProcess (hc ω) ⊥) s))

variable [NormedAddCommGroup E] {X : ι → Ω → E}

/-- Let `X` be a strongly adapted process whose paths are right-continuous and have locally bounded
variation. If `X` has locally integrable supremum, then it has locally integrable variation. No
condition on the filtration is needed. -/
theorem TauCeti.HasLocallyIntegrableSup.locally_lintegral_eVariationOn_lt_top [MeasurableSpace ι]
    [IsFiniteMeasure P] (hXs : HasLocallyIntegrableSup X 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P := by
  obtain ⟨τ, hτ, hsup⟩ := locally_iff_stopIndicator.1 (hasLocallyIntegrableSup_iff.1 hXs)
  have hσ := hX.isLocalizingSequence_leastGE_eVariationOn hc hv P
  set σ : ℕ → Ω → WithTop ι := fun n ↦ leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) n
  -- Deterministic times `T n`, each of which cuts the times of `ι` at a time `w n`.
  obtain ⟨T, hT, hT_top, hTw⟩ := WithTop.exists_monotone_tendsto_top_min_eq (ι := ι)
  choose w hw using hTw
  have hTloc : IsLocalizingSequence 𝓕 (fun n _ ↦ T n) P :=
    ⟨⟨fun n ↦ by simp [IsStoppingTime], .of_forall fun _ ↦ hT_top⟩, .of_forall fun _ ↦ hT⟩
  refine locally_iff_stopIndicator.2 ⟨_, (hσ.min hTloc).min hτ, fun n ↦ ?_⟩
  set Y := stopIndicator (τ n) X
  have hle (ω : Ω) : eVariationOn (stopIndicator ((σ n ⊓ fun _ ↦ T n) ⊓ τ n) X · ω) univ ≤
      n + 2 * ⨆ s ≤ w n, ‖Y s ω‖ₑ := by
    rw [← stopIndicator_stopIndicator]
    refine (eVariationOn_stopIndicator_univ_le_biSup _ _ ω).trans (iSup₂_le fun t ht ↦ ?_)
    have htw : t ≤ w n := by
      have := hw n t
      rw [min_eq_left (ht.trans inf_le_right), WithTop.coe_inj] at this
      exact this ▸ min_le_left _ _
    refine (eVariationOn.Iic_le_add_two_mul_biSup_eNorm (r := n) fun s hs ↦ ?_).trans ?_
    · -- Before `σ n`, the variation of `X` is less than `n`, and that of `Y` is not larger.
      refine (eVariationOn_stopIndicator_le _ _ ω (IsLowerSet.Iic s)).trans (le_of_lt ?_)
      exact not_le.1 (Function.notMem_of_lt_hittingAfter bot_le
        ((WithTop.coe_lt_coe.2 hs).trans_le (ht.trans inf_le_left)))
    · gcongr with s
      exact iSup_mono' fun hs ↦ ⟨hs.trans htw, le_rfl⟩
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top P _),
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top ((hsup n).lintegral_biSup_lt_top (w n))⟩

namespace MeasureTheory.StronglyAdapted

/-- Let `X` be a strongly adapted process whose paths are right-continuous and have locally bounded
variation. If the jumps of `X` are almost surely bounded by a random variable with finite integral,
for instance by a constant, then `X` has locally integrable variation. The jump at a time `t` is the
difference with the left limit at `t`, or with the value at the predecessor of `t` if there is
one. No condition on the filtration is needed. -/
theorem locally_lintegral_eVariationOn_lt_top_of_jump_le
    [CompleteSpace E] [IsFiniteMeasure P] (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ)
    {ξ : Ω → ℝ} (hξ : HasFiniteIntegral ξ P)
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ ξ ω)
    (hlim : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ ξ ω) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P := by
  refine locally_iff_stopIndicator.2
    ⟨_, hX.isLocalizingSequence_leastGE_eVariationOn hc hv P, fun n ↦ ?_⟩
  have hle : ∀ᵐ ω ∂P, eVariationOn (stopIndicator
      (leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) (n : ℝ≥0∞)) X · ω) univ ≤ n + ‖ξ ω‖ₑ := by
    filter_upwards [hcov, hlim] with ω hcov hlim
    refine (eVariationOn_stopIndicator_univ_le_biSup _ _ ω).trans (iSup₂_le fun t ht ↦ ?_)
    have hedist {x : E} (h : ‖X t ω - x‖ ≤ ξ ω) : edist x (X t ω) ≤ ‖ξ ω‖ₑ := by
      rw [edist_comm, eDist_eq_eNorm_sub]
      exact eNorm_le_iff_norm_le.2 (h.trans (Real.le_norm_self _))
    exact eVariationOn.Iic_le_add_of_tendsto_nhdsLT
      (fun y hy ↦ (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le
        ((WithTop.coe_lt_coe.2 hy).trans_le ht))).le)
      (fun y hy ↦ hedist (hcov y t hy)) (((hv ω).isCadlag (hc ω)).tendsto_nhdsLT_leftLim t)
      (hedist (hlim t))
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  exact ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top P _), hξ⟩

/-- **Locally integrable variation and locally integrable supremum.** Let `X` be a strongly
adapted process whose paths are right-continuous and have locally bounded variation. Then `X` has
locally integrable supremum if and only if it has locally integrable variation. No condition on the
filtration is needed, and the initial value `X ⊥` need not be integrable. -/
theorem hasLocallyIntegrableSup_iff_locally_lintegral_eVariationOn_lt_top
    [MeasurableSpace ι] [OpensMeasurableSpace ι] [IsFiniteMeasure P] (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) :
    HasLocallyIntegrableSup X 𝓕 P ↔
      Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P :=
  ⟨fun h ↦ h.locally_lintegral_eVariationOn_lt_top hX hc hv,
    hX.hasLocallyIntegrableSup_of_locally_lintegral_eVariationOn_lt_top hc⟩

end MeasureTheory.StronglyAdapted

end Localization
