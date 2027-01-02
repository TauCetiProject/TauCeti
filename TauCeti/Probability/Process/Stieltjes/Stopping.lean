/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.MeasureTheory.Measure.Stieltjes.Variation
import TauCeti.Probability.Process.StochasticInterval

/-!
# The Doléans measure of a stopped increasing process

Let `A` be a process with nondecreasing right-continuous paths and `τ` a random time. On each path,
the Stieltjes measure of the process `1_{τ > ⊥} A^τ` (`MeasureTheory.stopIndicator τ A`) is the
restriction to `{t | t ≤ τ ω}` of the Stieltjes measure of `A`. When `τ` is a stopping time, the
same holds for the Doléans measures on `ι × Ω`, with the stochastic interval
`{(t, ω) | t ≤ τ ω}`.

If `τ n` is almost surely nondecreasing and tends almost surely to `⊤`, for instance if it is a
localizing sequence, then these stochastic intervals increase to the whole space up to a null set of
the Doléans measure. So the Doléans measure of a process is determined by those of the stopped
processes `1_{τ n > ⊥} A^{τ n}`.

For a process `X` of finite variation and a random time `τ`, these restrictions bound the Doléans
measure of the variation process before `τ` by the expected total variation of `1_{τ > ⊥} X^τ`.

## Main statements

* `TauCeti.stieltjesMeasureOfMono_stopIndicator`: the Stieltjes measure of a path of
  `1_{τ > ⊥} A^τ` is a restriction of the Stieltjes measure of the path of `A`.
* `MeasureTheory.Measure.doleansMeasureOfMono_stopIndicator`: the Doléans measure of
  `1_{τ > ⊥} A^τ` is the restriction of the Doléans measure of `A` to `{(t, ω) | t ≤ τ ω}`.
* `MeasureTheory.Measure.doleansMeasureOfMono_eq_iSup_inter`: the Doléans measure of a set is the
  supremum of the measures of its intersections with `{(t, ω) | t ≤ τ n ω}`.
* `MeasureTheory.Measure.trim_doleansMeasureOfMono_eq_iff_stopIndicator`: the Doléans measures of
  `A` and `B` agree on the predictable σ-algebra if and only if those of the processes stopped along
  a localizing sequence do.
* `TauCeti.HasLocallyIntegrableVariation.of_trim_doleansMeasureOfMono_eq`: if the Doléans measures
  of `A` and `B` agree on the predictable σ-algebra and `A` has locally integrable variation, then
  so does `B`, provided that `P` is s-finite and the closed intervals of `ι` are compact.
* `TauCeti.HasFiniteVariation.doleansMeasureOfMono_variationProcess_le_lintegral_eVariationOn`:
  before `τ`, the Doléans measure of the variation process of `X` is at most the expected total
  variation of `1_{τ > ⊥} X^τ`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Doleans.lean` by Rémy Degenne, declarations
`stieltjesMeasureOfMono_stopIndicator`, `doleansMeasureOfMono_stopIndicator` and
`doleansMeasureOfMono_eq_iSup_inter`. Here neither the process nor the stopped process is assumed to
be adapted, and the random times of `doleansMeasureOfMono_eq_iSup_inter` are nondecreasing only
almost surely.
`TauCeti.HasFiniteVariation.doleansMeasureOfMono_variationProcess_le_lintegral_eVariationOn` follows
`stieltjesMeasureOfMono_variationProcess_le` in `BrownianMotion/Compensator/Banach.lean`, by Rémy
Degenne, at the same commit, stated here for the Doléans measure.

## References

* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter V.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [SecondCountableTopology ι] {A B : ι → Ω → ℝ}

namespace TauCeti

/-- The Stieltjes measure of a path of the stopped process `1_{τ > ⊥} A^τ` is the restriction to
`{t | t ≤ τ ω}` of the Stieltjes measure of the path of `A`. Nothing is assumed on the dependence of
the random time `τ` on `ω`. -/
theorem stieltjesMeasureOfMono_stopIndicator [OrderBot ι] [CompactIccSpace ι]
    {τ : Ω → WithTop ι} {ω : Ω} (hA_mono : Monotone (A · ω)) (hA_rc : IsRightContinuous (A · ω)) :
    stieltjesMeasureOfMono (stopIndicator τ A · ω)
      = (stieltjesMeasureOfMono (A · ω)).restrict {t | (t : WithTop ι) ≤ τ ω} := by
  refine (hA_mono.stopIndicator.eq_stieltjesMeasureOfMono_of_measure_Ioc hA_rc.stopIndicator
    (fun a b hab ↦ ?_) (Measure.absolutelyContinuous_of_le Measure.restrict_le_self
      (stieltjesMeasureOfMono_botSet _))).symm
  rw [Measure.restrict_apply measurableSet_Ioc]
  rcases le_or_gt (τ ω) a with ha | ha
  · -- the path is constant from `a` on
    have h_empty : Ioc a b ∩ {t | (t : WithTop ι) ≤ τ ω} = ∅ := by
      ext t
      simpa using fun hat _ ↦ ha.trans_lt (WithTop.coe_lt_coe.2 hat)
    rw [h_empty, measure_empty, stopIndicator_apply_eq_of_le ha hab.le, sub_self,
      ENNReal.ofReal_zero]
  rw [stopIndicator_apply_of_lt ha]
  rcases le_or_gt (b : WithTop ι) (τ ω) with hb | hb
  · -- the path is not stopped before `b`
    have h_inter : Ioc a b ∩ {t | (t : WithTop ι) ≤ τ ω} = Ioc a b :=
      inter_eq_left.2 fun t ht ↦ (WithTop.coe_le_coe.2 ht.2).trans hb
    rw [h_inter, hA_mono.stieltjesMeasureOfMono_Ioc hA_rc,
      stopIndicator_apply_of_le (bot_le.trans_lt ha) hb]
  · -- the path is stopped at a time `u` of `(a, b)`
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hb.ne_top
    have h_inter : Ioc a b ∩ {t | (t : WithTop ι) ≤ τ ω} = Ioc a u := by
      ext t
      rw [← hu, WithTop.coe_lt_coe] at hb
      simpa [← hu] using fun (htu : t ≤ u) _ ↦ htu.trans hb.le
    rw [h_inter, hA_mono.stieltjesMeasureOfMono_Ioc hA_rc,
      stopIndicator_apply_eq_of_le hu.ge (WithTop.coe_le_coe.1 (hu.trans_le hb.le)),
      stopIndicator_apply_of_le (bot_le.trans_lt ha) hu.le]

end TauCeti

namespace MeasureTheory.Measure

open ProbabilityTheory TauCeti

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The Doléans measure of the stopped process `1_{τ > ⊥} A^τ` is the restriction of the Doléans
measure of `A` to the stochastic interval `{(t, ω) | t ≤ τ ω}`, for every stopping time `τ`. The
process `A` need not be adapted. -/
theorem doleansMeasureOfMono_stopIndicator [OrderBot ι] [CompactIccSpace ι] {𝓕 : Filtration ι mΩ}
    {τ : Ω → WithTop ι} (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hτ : IsStoppingTime 𝓕 τ) :
    P.doleansMeasureOfMono (stopIndicator τ A)
      = (P.doleansMeasureOfMono A).restrict {p | (p.1 : WithTop ι) ≤ τ p.2} := by
  by_cases hP : SFinite P
  swap
  · simp [hP]
  have hD : MeasurableSet {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} :=
    𝓕.predictable_le_prod _ hτ.measurableSet_predictable_ge
  have hA' := measurable_stieltjesMeasureOfMono hA hA_mono hA_rc
  have h_section (C : Set (ι × Ω)) (hC : MeasurableSet C) (ω : Ω) :
      stieltjesMeasureOfMono (stopIndicator τ A · ω) ((fun t ↦ (t, ω)) ⁻¹' C)
        = stieltjesMeasureOfMono (A · ω)
          ((fun t ↦ (t, ω)) ⁻¹' (C ∩ {p | (p.1 : WithTop ι) ≤ τ p.2})) := by
    rw [stieltjesMeasureOfMono_stopIndicator (hA_mono ω) (hA_rc ω),
      restrict_apply (measurable_prodMk_right hC), preimage_inter,
      preimage_ofPred_eq (p := fun p : ι × Ω ↦ (p.1 : WithTop ι) ≤ τ p.2)]
  have hA_stop : Measurable fun ω ↦ stieltjesMeasureOfMono (stopIndicator τ A · ω) := by
    refine measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h := Kernel.measurable_kernel_prodMk_left (κ := stieltjesKernelOfMono A)
      (measurable_swap ((measurable_fst hs).inter hD))
    simp_rw [stieltjesMeasureOfMono_stopIndicator (hA_mono _) (hA_rc _), restrict_apply hs]
    simpa only [stieltjesKernelOfMono_apply hA', preimage_inter, preimage_preimage,
      preimage_ofPred_eq, Prod.fst_swap, Prod.snd_swap, preimage_id'] using h
  ext C hC
  rw [restrict_apply hC, doleansMeasureOfMono_apply hA_stop hC,
    doleansMeasureOfMono_apply hA' (hC.inter hD)]
  exact lintegral_congr (h_section C hC)

/-- If the random times `τ n` are almost surely nondecreasing and tend almost surely to `⊤`, for
instance if they form a localizing sequence, then the Doléans measure of a set is the supremum of
the measures of its intersections with the stochastic intervals `{(t, ω) | t ≤ τ n ω}`. Neither the
set nor the random times need be measurable. -/
theorem doleansMeasureOfMono_eq_iSup_inter (A : ι → Ω → ℝ) {τ : ℕ → Ω → WithTop ι}
    (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ · ω)) (hτ_top : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (S : Set (ι × Ω)) :
    P.doleansMeasureOfMono A S
      = ⨆ n, P.doleansMeasureOfMono A (S ∩ {p | (p.1 : WithTop ι) ≤ τ n p.2}) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ measure_mono inter_subset_left)
  let G : Set Ω := {ω | Monotone (τ · ω) ∧ Tendsto (τ · ω) atTop (𝓝 ⊤)}
  have hG : P Gᶜ = 0 := mem_ae_iff.1 (hτ_mono.and hτ_top)
  -- on `G` the stochastic intervals increase to the whole time set
  let D (n : ℕ) : Set (ι × Ω) := S ∩ {p | (p.1 : WithTop ι) ≤ τ n p.2} ∩ univ ×ˢ G
  have hD_mono : Monotone D := fun n m hnm p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans (hp.2.2.1 hnm)⟩, hp.2⟩
  have hS : S ⊆ (⋃ n, D n) ∪ univ ×ˢ Gᶜ := by
    intro p hp
    by_cases hpG : p.2 ∈ G
    · obtain ⟨n, hn⟩ := (hpG.2.eventually (lt_mem_nhds (WithTop.coe_lt_top p.1))).exists
      exact .inl (mem_iUnion.2 ⟨n, ⟨hp, hn.le⟩, mem_univ _, hpG⟩)
    · exact .inr ⟨mem_univ _, hpG⟩
  calc P.doleansMeasureOfMono A S
      ≤ P.doleansMeasureOfMono A (⋃ n, D n) + P.doleansMeasureOfMono A (univ ×ˢ Gᶜ) :=
        (measure_mono hS).trans (measure_union_le _ _)
    _ = ⨆ n, P.doleansMeasureOfMono A (D n) := by
        rw [doleansMeasureOfMono_univ_prod_eq_zero A hG, add_zero, hD_mono.measure_iUnion]
    _ ≤ _ := iSup_mono fun n ↦ measure_mono inter_subset_left

/-- Along a localizing sequence `τ`, the Doléans measures of `A` and `B` agree on the predictable
σ-algebra if and only if, for all `n`, so do those of the stopped processes `1_{τ n > ⊥} A^{τ n}`
and `1_{τ n > ⊥} B^{τ n}`. -/
theorem trim_doleansMeasureOfMono_eq_iff_stopIndicator [OrderBot ι] [CompactIccSpace ι]
    {𝓕 : Filtration ι mΩ} {τ : ℕ → Ω → WithTop ι} (hτ : IsLocalizingSequence 𝓕 τ P)
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hB : ∀ t, Measurable (B t))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod ↔
      ∀ n, (P.doleansMeasureOfMono (stopIndicator (τ n) A)).trim 𝓕.predictable_le_prod
        = (P.doleansMeasureOfMono (stopIndicator (τ n) B)).trim 𝓕.predictable_le_prod := by
  have hD (n : ℕ) := (hτ.isStoppingTime n).measurableSet_predictable_ge
  simp only [doleansMeasureOfMono_stopIndicator hA hA_mono hA_rc (hτ.isStoppingTime _),
    doleansMeasureOfMono_stopIndicator hB hB_mono hB_rc (hτ.isStoppingTime _),
    ← restrict_trim 𝓕.predictable_le_prod _ (hD _)]
  refine ⟨fun h n ↦ by rw [h], fun h ↦ ?_⟩
  refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
  rw [trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS,
    doleansMeasureOfMono_eq_iSup_inter A hτ.mono hτ.tendsto_top,
    doleansMeasureOfMono_eq_iSup_inter B hτ.mono hτ.tendsto_top]
  refine iSup_congr fun n ↦ ?_
  have hn := congrArg (fun μ ↦ μ S) (h n)
  rwa [@restrict_apply _ 𝓕.predictable _ _ _ hS, @restrict_apply _ 𝓕.predictable _ _ _ hS,
    trim_measurableSet_eq _ (hS.inter (hD n)), trim_measurableSet_eq _ (hS.inter (hD n))] at hn

end MeasureTheory.Measure

namespace TauCeti

open ProbabilityTheory

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Let `P` be s-finite and let the closed intervals of `ι` be compact. Consider two processes with
measurable values and nondecreasing right-continuous paths, whose Doléans measures agree on the
predictable σ-algebra. If one of them has locally integrable variation, then so does the other. The
processes need not be adapted. If `P` is not s-finite, then all Doléans measures are `0` and carry
no information. -/
theorem HasLocallyIntegrableVariation.of_trim_doleansMeasureOfMono_eq
    [OrderBot ι] [CompactIccSpace ι] [SFinite P] {𝓕 : Filtration ι mΩ}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P)
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod)
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    HasLocallyIntegrableVariation B 𝓕 P := by
  obtain ⟨τ, hτ, h_int⟩ := hasLocallyIntegrableVariation_iff.1 hA_int
  refine hasLocallyIntegrableVariation_iff.2 ⟨τ, hτ, fun n ↦
    ⟨(hasFiniteVariation_of_monotone hB_mono hB_rc).stopIndicator (τ n), ?_⟩⟩
  -- The expected variation of a stopped process is the total mass of its Doléans measure.
  have h_mass {X : ι → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hX_mono : ∀ ω, Monotone (X · ω))
      (hX_rc : ∀ ω, IsRightContinuous (X · ω)) :
      ∫⁻ ω, eVariationOn (stopIndicator (τ n) X · ω) univ ∂P
        = (P.doleansMeasureOfMono (stopIndicator (τ n) X)).trim 𝓕.predictable_le_prod univ := by
    rw [trim_measurableSet_eq _ .univ, Measure.doleansMeasureOfMono_univ_eq_lintegral_eVariationOn
      (fun t ↦ (stronglyMeasurable_stopIndicator (fun s ↦ (hX s).stronglyMeasurable) hX_rc
        (hτ.isStoppingTime n) t).measurable)
      (fun ω ↦ (hX_mono ω).stopIndicator) fun ω ↦ (hX_rc ω).stopIndicator]
  have h_trim := (Measure.trim_doleansMeasureOfMono_eq_iff_stopIndicator hτ hA hA_mono hA_rc hB
    hB_mono hB_rc).1 h n
  have h_lt := (h_int n).lintegral_eVariationOn_lt_top
  rwa [h_mass hA hA_mono hA_rc, h_trim, ← h_mass hB hB_mono hB_rc] at h_lt

section VariationProcess

variable [OrderBot ι] [CompactIccSpace ι] {F : Type*} [NormedAddCommGroup F] {X : ι → Ω → F}

/-- The Stieltjes measures of the paths of the variation process of a process of finite variation
with strongly measurable values form a measurable family. -/
theorem HasFiniteVariation.measurable_stieltjesMeasureOfMono_variationProcess
    (hX : HasFiniteVariation X) (hXm : ∀ t, StronglyMeasurable (X t)) :
    Measurable fun ω ↦ stieltjesMeasureOfMono (TauCeti.variationProcess X ⊥ · ω) := by
  have hV : StronglyAdapted (Filtration.const ι mΩ le_rfl) (TauCeti.variationProcess X ⊥) :=
    StronglyAdapted.variationProcess (fun t ↦ hXm t) hX.isRightContinuous
  exact measurable_stieltjesMeasureOfMono (fun t ↦ (hV t).measurable)
    (fun ω ↦ (hX.locallyBoundedVariationOn ω).monotone_variationProcess ⊥)
    (hX.variationProcess ⊥).isRightContinuous

/-- The Doléans measure of the variation process of a process `X` of finite variation gives to a set
of times before `τ` at most the expected total variation of `X` stopped at `τ`. -/
theorem HasFiniteVariation.doleansMeasureOfMono_variationProcess_le_lintegral_eVariationOn
    (hX : HasFiniteVariation X)
    {τ : Ω → WithTop ι} {C : Set (ι × Ω)} (hC : MeasurableSet C)
    (hCτ : ∀ p ∈ C, (p.1 : WithTop ι) ≤ τ p.2) :
    P.doleansMeasureOfMono (TauCeti.variationProcess X ⊥) C
      ≤ ∫⁻ ω, eVariationOn (MeasureTheory.stopIndicator τ X · ω) univ ∂P := by
  -- otherwise the Doléans measure is `0`
  by_cases hP : SFinite P
  swap
  · simp [hP]
  by_cases hV : Measurable fun ω ↦ stieltjesMeasureOfMono (TauCeti.variationProcess X ⊥ · ω)
  swap
  · simp [Measure.doleansMeasureOfMono_of_not_measurable P hV]
  rw [Measure.doleansMeasureOfMono_apply hV hC]
  refine lintegral_mono fun ω ↦ ?_
  have hv := hX.locallyBoundedVariationOn ω
  have hV_mono := hv.monotone_variationProcess ⊥
  have hV_rc := hv.isRightContinuous_variationProcess (hX.isRightContinuous ω) ⊥
  have hsec : (fun u ↦ (u, ω)) ⁻¹' C ⊆ {u | (u : WithTop ι) ≤ τ ω} := fun u hu ↦ hCτ _ hu
  rw [← Measure.restrict_eq_self _ hsec, ← stieltjesMeasureOfMono_stopIndicator hV_mono hV_rc]
  refine (measure_mono (subset_univ _)).trans_eq ?_
  rw [hV_mono.stopIndicator.stieltjesMeasureOfMono_univ_eq_eVariationOn hV_rc.stopIndicator,
    ← variationProcess_stopIndicator,
    LocallyBoundedVariationOn.eVariationOn_variationProcess hv.stopIndicator ⊥]

end VariationProcess

end TauCeti
