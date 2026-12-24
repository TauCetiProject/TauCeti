/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.Process.StopIndicator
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

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Doleans.lean` by Rémy Degenne, declarations
`stieltjesMeasureOfMono_stopIndicator`, `doleansMeasureOfMono_stopIndicator` and
`doleansMeasureOfMono_eq_iSup_inter`. Here neither the process nor the stopped process is assumed to
be adapted, and the random times of the last statement are nondecreasing only almost surely.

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
  have h_mono : Monotone (stopIndicator τ A · ω) := by
    rw [stopIndicator_def]
    exact hA_mono.stoppedProcess_indicator _
  have h_rc : IsRightContinuous (stopIndicator τ A · ω) :=
    prop_stopIndicator_of_prop continuous_const.isRightContinuous
      (fun _ _ _ hf ↦ hf.comp_monotone (monotone_id.min monotone_const)
        (continuous_id.min continuous_const).isRightContinuous) hA_rc
  refine (h_mono.eq_stieltjesMeasureOfMono_of_measure_Ioc h_rc (fun a b hab ↦ ?_)
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self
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
      restrict_apply (measurable_prodMk_right hC)]
    rfl
  have hA_stop : Measurable fun ω ↦ stieltjesMeasureOfMono (stopIndicator τ A · ω) := by
    refine measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h := Kernel.measurable_kernel_prodMk_left (κ := stieltjesKernelOfMono A)
      (measurable_swap ((measurable_fst hs).inter hD))
    simp only [stieltjesKernelOfMono_apply hA'] at h
    exact (funext (h_section _ (measurable_fst hs)) : _ = _) ▸ h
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
  have hG : P Gᶜ = 0 := hτ_mono.and hτ_top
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
