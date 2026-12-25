/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.Process.Variation
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
import TauCeti.MeasureTheory.VectorMeasure.Measurability
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Random
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Predictable.Stieltjes
import TauCeti.Topology.Order.Cadlag

/-!
# Predictable compensators of processes of integrable variation in Banach spaces

Let `A` be an adapted process with right-continuous paths of finite variation, with values in a
Banach space `F` with the Radon–Nikodým property, such that the total variation of `A` is
integrable. Its variation process `V = TauCeti.variationProcess A ⊥` is a real nondecreasing
process. This file deduces a predictable compensator of `A` from one of `V`: if `W` is a predictable
nondecreasing right-continuous process such that `V - W` is a martingale, then there is a
predictable process `g` with `‖g‖ ≤ 1` such that `A - A ⊥ - ∫ g dW` is a martingale.

More generally `W` may be any predictable nondecreasing right-continuous process whose Doléans
measure agrees with that of `V` on predictable sets. If the variation process `V` is itself
predictable, one can take `W = V`.

The time index is a linear order with a bottom element, a second-countable order topology and
compact closed intervals. It may have gaps, as `ℕ` has. The filtration is σ-finite for `P`, and need
not be complete or right-continuous.

## Main statements

* `MeasureTheory.StronglyAdapted.exists_martingale_sub_setIntegral_stieltjesMeasureOfMono`:
  existence of the density `g`.
* `MeasureTheory.StronglyAdapted.exists_isStronglyPredictable_martingale_sub`: existence of a
  predictable compensator `C` of `A`, given a predictable compensator of the variation process. The
  process `C` starts at `0`, has right-continuous paths of finite variation, and its expected total
  variation is at most that of `A`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Banach.lean` by Rémy Degenne, declarations
`HasFiniteVariation.exists_isStronglyPredictable_density` and
`HasLocallyIntegrableVariation.exists_isLocalMartingale_sub_stieltjesIntegralProcess`. There the
variation of `A` is locally integrable and the conclusion is that `A - ∫ g dW` is a local
martingale. Here the variation is integrable and the conclusion is a martingale.
-/

public section

open Filter ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup F]
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A : ι → Ω → F} {W : ι → Ω → ℝ}

/-! ### The Stieltjes vector measures of the paths -/

/-- The Stieltjes vector measures of the paths of finite total variation of a right-continuous
process form a random vector measure, dominated by the Stieltjes measures of the variation
process. -/
private lemma exists_randomVectorMeasure [CompleteSpace F] (hA : ∀ t, StronglyMeasurable (A t))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) :
    ∃ μ : Ω → VectorMeasure ι F, (∀ s, StronglyMeasurable fun ω ↦ μ ω s) ∧
      ∀ ω, BoundedVariationOn (A · ω) univ →
        (∀ a b, a ≤ b → μ ω (Ioc a b) = A b ω - A a ω) ∧
        ∀ s, ‖μ ω s‖ₑ ≤ stieltjesMeasureOfMono (variationProcess A ⊥ · ω) s := by
  classical
  have h_lim (ω : Ω) : (A · ω).rightLim = (A · ω) := (hA_rc ω).rightLim_eq
  let μ (ω : Ω) : VectorMeasure ι F :=
    if h : BoundedVariationOn (A · ω) univ then h.stieltjesMeasure else 0
  have hμ {ω : Ω} (h : BoundedVariationOn (A · ω) univ) : μ ω = h.stieltjesMeasure := dite_eq_left h
  have hμ_Ioc {ω : Ω} (h : BoundedVariationOn (A · ω) univ) {a b : ι} (hab : a ≤ b) :
      μ ω (Ioc a b) = A b ω - A a ω := by
    rw [hμ h, h.stieltjesMeasure_Ioc hab, h_lim]
  -- the total variation is measurable, so it suffices to evaluate the measures where it is finite
  have hN : MeasurableSet {ω | BoundedVariationOn (A · ω) univ} :=
    ((measurable_eVariationOn_of_isRightContinuousOn (s := univ) (fun t _ ↦ hA t)
      fun ω ↦ (hA_rc ω).isRightContinuousOn) (measurableSet_singleton ∞)).compl
  have hμ_Iic (b : ι) : StronglyMeasurable fun ω ↦ μ ω (Iic b) := by
    convert ((hA b).sub (hA ⊥)).indicator hN using 1
    ext ω
    by_cases h : BoundedVariationOn (A · ω) univ
    · rw [indicator_of_mem h, ← Icc_bot, ← insert_left_Ioc bot_le, insert_eq,
        VectorMeasure.of_union (by simp) (measurableSet_singleton ⊥) measurableSet_Ioc,
        hμ_Ioc h bot_le, hμ h, h.stieltjesMeasure_singleton_of_isBot isBot_bot, h_lim]
      simp
    · rw [indicator_of_notMem h]
      simp [μ, h]
  refine ⟨μ, VectorMeasure.stronglyMeasurable_apply_of_isPiSystem μ
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ι)) isPiSystem_Iic ?_ ?_,
    fun ω h ↦ ⟨fun a b hab ↦ hμ_Ioc h hab, fun s ↦ ?_⟩⟩
  · obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    have h_univ : ⋃ n, Iic (u n) = univ := iUnion_eq_univ_iff.2 fun x ↦
      (hu.eventually_ge_atTop x).exists
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hμ_Iic (u n))
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    rw [← h_univ]
    exact (μ ω).tendsto_vectorMeasure_iUnion_atTop_nat (monotone_Iic.comp hu_mono)
      fun n ↦ measurableSet_Iic
  · rintro _ ⟨b, rfl⟩
    exact hμ_Iic b
  · rw [hμ h]
    refine (VectorMeasure.eNorm_measure_le_variation _ _).trans_eq ?_
    simp only [h.variation_stieltjesMeasure_of_isRightContinuous (hA_rc ω) ⊥,
      variationProcess_apply]

/-! ### The variation process -/

/-- The Doléans measure of the variation process has total mass the expected total variation. -/
private lemma doleansMeasureOfMono_variationProcess_univ [SFinite P]
    (hA : StronglyAdapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_bv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ) :
    P.doleansMeasureOfMono (variationProcess A ⊥) univ = ∫⁻ ω, eVariationOn (A · ω) univ ∂P := by
  rw [Measure.doleansMeasureOfMono_univ_eq_lintegral_eVariationOn
    (fun t ↦ (((hA.variationProcess hA_rc) t).mono (𝓕.le t)).measurable)
    (fun ω ↦ (hA_bv ω).monotone_variationProcess ⊥)
    fun ω ↦ (hA_bv ω).isRightContinuous_variationProcess (hA_rc ω) ⊥]
  exact lintegral_congr fun ω ↦ (hA_bv ω).eVariationOn_variationProcess ⊥

/-! ### Compensators -/

variable [NormedSpace ℝ F]

/-- The predictable density `g`, and its integrals over the predictable rectangles. -/
private lemma exists_predictable_density [SFinite P] [IsFiniteMeasure (P.doleansMeasureOfMono W)]
    (hF : HasRNP F) (hA : StronglyAdapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_bv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA_int : ∫⁻ ω, eVariationOn (A · ω) univ ∂P ≠ ∞)
    (hW_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (W · ω))
    (hVW : ∀ S, MeasurableSet[𝓕.predictable] S →
      P.doleansMeasureOfMono (variationProcess A ⊥) S = P.doleansMeasureOfMono W S) :
    ∃ g : ι × Ω → F, StronglyMeasurable[𝓕.predictable] g ∧ (∀ p, ‖g p‖ ≤ 1) ∧
      ∀ s t, s ≤ t → ∀ G, MeasurableSet[𝓕 s] G →
        ∫ ω in G, ∫ u in Ioc s t, g (u, ω) ∂stieltjesMeasureOfMono (W · ω) ∂P
          = ∫ ω in G, (A t ω - A s ω) ∂P := by
  have : CompleteSpace F := hF.completeSpace
  have hA_meas (t : ι) : StronglyMeasurable (A t) := (hA t).mono (𝓕.le t)
  have hV_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (variationProcess A ⊥ · ω) :=
    measurable_stieltjesMeasureOfMono
      (fun t ↦ (((hA.variationProcess hA_rc) t).mono (𝓕.le t)).measurable)
      (fun ω ↦ (hA_bv ω).monotone_variationProcess ⊥)
      fun ω ↦ (hA_bv ω).isRightContinuous_variationProcess (hA_rc ω) ⊥
  have hA_fin : ∀ᵐ ω ∂P, BoundedVariationOn (A · ω) univ :=
    (ae_lt_top (measurable_eVariationOn_of_isRightContinuousOn (fun t _ ↦ hA_meas t)
      fun ω ↦ (hA_rc ω).isRightContinuousOn) hA_int).mono fun ω h ↦ h.ne
  obtain ⟨μ, hμ_meas, hμ⟩ := exists_randomVectorMeasure hA_meas hA_rc
  -- `g` is the density of the average of the Stieltjes measures of the paths of `A`
  obtain ⟨g, hg, hg_le, hgμ⟩ := hF.exists_setIntegral_eq_integral_preimage_prodMk_right
    (P := P) (fun s _ ↦ hμ_meas s) (κ := stieltjesKernelOfMono (variationProcess A ⊥))
    (hA_fin.mono fun ω h s _ ↦ by
      rw [stieltjesKernelOfMono_apply hV_meas]
      exact (hμ ω h).2 s)
    𝓕.predictable_le_prod (ρ := P.doleansMeasureOfMono W) fun S hS ↦ by
      rw [← hVW S hS, Measure.doleansMeasureOfMono_apply hV_meas (𝓕.predictable_le_prod S hS)]
      simp only [stieltjesKernelOfMono_apply hV_meas, le_refl]
  refine ⟨g, hg, hg_le, fun s t hst G hG ↦ ?_⟩
  have hG' : MeasurableSet G := 𝓕.le s G hG
  rw [← Measure.setIntegral_doleansMeasureOfMono_prod hW_meas measurableSet_Ioc hG'
      (Integrable.of_bound (hg.mono 𝓕.predictable_le_prod).aestronglyMeasurable 1
        (ae_of_all _ hg_le)).integrableOn,
    hgμ _ (measurableSet_predictable_Ioc_prod s t hG), ← integral_indicator hG']
  refine integral_congr_ae (hA_fin.mono fun ω h ↦ ?_)
  by_cases hω : ω ∈ G
  · simpa [hω] using (hμ ω h).1 s t hst
  · simp [hω]

variable [SigmaFiniteFiltration P 𝓕]

/-- **Predictable density with respect to an increasing process.** Let `A` be an adapted process
with right-continuous paths of finite variation and integrable total variation, with values in a
space with the Radon–Nikodým property. Let `W` be a predictable process with nondecreasing
right-continuous paths, whose Doléans measure agrees on predictable sets with that of the variation
process of `A`. Then there is a predictable process `g` with `‖g‖ ≤ 1` such that `A - A ⊥ - ∫ g dW`
is a martingale. The hypothesis on `W` holds if `W` is the compensator of the variation process
(`MeasureTheory.Martingale.doleansMeasureOfMono_eq`). -/
theorem StronglyAdapted.exists_martingale_sub_setIntegral_stieltjesMeasureOfMono (hF : HasRNP F)
    (hA : StronglyAdapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_bv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA_int : ∫⁻ ω, eVariationOn (A · ω) univ ∂P ≠ ∞)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hVW : ∀ S, MeasurableSet[𝓕.predictable] S →
      P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) S = P.doleansMeasureOfMono W S) :
    ∃ g : ι → Ω → F, IsStronglyPredictable 𝓕 g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      Martingale (fun t ω ↦ A t ω - A ⊥ ω
        - ∫ s in Ioc ⊥ t, g s ω ∂stieltjesMeasureOfMono (W · ω)) 𝓕 P := by
  have : CompleteSpace F := hF.completeSpace
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hW_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (W · ω) :=
    measurable_stieltjesMeasureOfMono (fun t ↦ ((hW.stronglyAdapted t).mono (𝓕.le t)).measurable)
      hW_mono hW_rc
  have : IsFiniteMeasure (P.doleansMeasureOfMono W) := ⟨by
    rw [← hVW univ (@MeasurableSet.univ _ 𝓕.predictable)]
    exact (doleansMeasureOfMono_variationProcess_univ hA hA_rc hA_bv).trans_lt hA_int.lt_top⟩
  obtain ⟨g, hg, hg_le, hgA⟩ := exists_predictable_density hF hA hA_rc hA_bv hA_int hW_meas hVW
  have hg_meas : StronglyMeasurable g := hg.mono 𝓕.predictable_le_prod
  have hg_pred : IsStronglyPredictable 𝓕 fun t ω ↦ g (t, ω) := .of_stronglyMeasurable_uncurry hg
  have hA_int' (t : ι) : Integrable (fun ω ↦ A t ω - A ⊥ ω) P := by
    refine ⟨(((hA t).mono (𝓕.le t)).sub ((hA ⊥).mono (𝓕.le ⊥))).aestronglyMeasurable,
      (lintegral_mono fun ω ↦ ?_).trans_lt hA_int.lt_top⟩
    rw [← eDist_eq_eNorm_sub]
    exact eVariationOn.edist_le (A · ω) (mem_univ t) (mem_univ ⊥)
  have hC_int (t : ι) :
      Integrable (fun ω ↦ ∫ s in Ioc ⊥ t, g (s, ω) ∂stieltjesMeasureOfMono (W · ω)) P := by
    have h := (((Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_le)).indicator
      ((measurableSet_Ioc (a := ⊥) (b := t)).prod (.univ : MeasurableSet (univ : Set Ω))) :
        Integrable _ (P.doleansMeasureOfMono W))).integral_stieltjesMeasureOfMono hW_meas
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by by_cases hs : s ∈ Ioc ⊥ t <;> simp_all)
  refine ⟨fun t ω ↦ g (t, ω), hg_pred, fun t ω ↦ hg_le _,
    (StronglyAdapted.martingale_iff_setIntegral_eq (fun t ↦ ((hA t).sub
      ((hA ⊥).mono (𝓕.mono bot_le))).sub ((hg_pred.setIntegral_stieltjesMeasureOfMono hW hW_mono
        hW_rc ⊥).stronglyAdapted t)) fun t ↦ (hA_int' t).sub (hC_int t)).2 fun s t hst G hG ↦ ?_⟩
  -- on `G`, the expected increments of `A` and of `∫ g dW` agree
  have h_eq := hgA s t hst G hG
  have h_sub (ω : Ω) := setIntegral_Ioc_sub_setIntegral_Ioc (f := fun u ↦ g (u, ω))
    (Measure.integrableOn_of_bounded (stieltjesMeasureOfMono_Ioc_ne_top (W · ω) ⊥ t)
      hg_pred.stronglyMeasurable_path.aestronglyMeasurable (ae_of_all _ fun u ↦ hg_le (u, ω)))
    bot_le hst
  simp only [← h_sub] at h_eq
  rw [integral_sub (hC_int t).integrableOn (hC_int s).integrableOn] at h_eq
  have h_eq' : ∫ ω in G, (A t ω - A s ω) ∂P
      = ∫ ω in G, (A t ω - A ⊥ ω) ∂P - ∫ ω in G, (A s ω - A ⊥ ω) ∂P := by
    simp only [← integral_sub (hA_int' t).integrableOn (hA_int' s).integrableOn,
      sub_sub_sub_cancel_right]
  simp only [Pi.sub_apply]
  rw [integral_sub (hA_int' s).integrableOn (hC_int s).integrableOn,
    integral_sub (hA_int' t).integrableOn (hC_int t).integrableOn, sub_eq_sub_iff_sub_eq_sub]
  simpa only [neg_sub] using congrArg Neg.neg (h_eq.trans h_eq').symm

/-- **Predictable compensators in spaces with the Radon–Nikodým property.** Let `A` be an adapted
process with right-continuous paths of finite variation and integrable total variation, with values
in a space with the Radon–Nikodým property. Suppose that the variation process of `A` has a
predictable compensator `W` with nondecreasing right-continuous paths. Then `A` has a predictable
compensator: there is a predictable process `C` with `C ⊥ = 0`, with right-continuous paths of
finite variation, such that `A - A ⊥ - C` is a martingale. The expected total variation of `C` is at
most that of `A`. -/
theorem StronglyAdapted.exists_isStronglyPredictable_martingale_sub (hF : HasRNP F)
    (hA : StronglyAdapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_bv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA_int : ∫⁻ ω, eVariationOn (A · ω) univ ∂P ≠ ∞)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hVW : Martingale (TauCeti.variationProcess A ⊥ - W) 𝓕 P) :
    ∃ C : ι → Ω → F, IsStronglyPredictable 𝓕 C ∧ C ⊥ = 0 ∧
      (∀ ω, IsRightContinuous (C · ω)) ∧ (∀ ω, LocallyBoundedVariationOn (C · ω) univ) ∧
      ∫⁻ ω, eVariationOn (C · ω) univ ∂P ≤ ∫⁻ ω, eVariationOn (A · ω) univ ∂P ∧
      Martingale (fun t ω ↦ A t ω - A ⊥ ω - C t ω) 𝓕 P := by
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hV_mono (ω : Ω) := (hA_bv ω).monotone_variationProcess ⊥
  have hV_rc (ω : Ω) := (hA_bv ω).isRightContinuous_variationProcess (hA_rc ω) ⊥
  have hV_meas (t : ι) : Measurable (TauCeti.variationProcess A ⊥ t) :=
    (((hA.variationProcess hA_rc) t).mono (𝓕.le t)).measurable
  have hV_int (t : ι) : Integrable
      (fun ω ↦ TauCeti.variationProcess A ⊥ t ω - TauCeti.variationProcess A ⊥ ⊥ ω) P := by
    refine ⟨((hV_meas t).sub (hV_meas ⊥)).aestronglyMeasurable,
      (lintegral_mono fun ω ↦ ?_).trans_lt hA_int.lt_top⟩
    rw [Real.eNorm_of_nonneg (sub_nonneg.2 (hV_mono ω bot_le))]
    simpa using ofReal_variationProcess_le A ⊥ t ω
  have hVW' (S : Set (ι × Ω)) (hS : MeasurableSet[𝓕.predictable] S) :=
    hVW.doleansMeasureOfMono_eq hV_meas hV_mono hV_rc hV_int hW_mono hW_rc hS
  obtain ⟨g, hg, hg_le, h_mart⟩ := hA.exists_martingale_sub_setIntegral_stieltjesMeasureOfMono hF
    hA_rc hA_bv hA_int hW hW_mono hW_rc hVW'
  have hg_path (ω : Ω) : StronglyMeasurable (g · ω) := hg.stronglyMeasurable_path
  have hg_int (ω : Ω) (t : ι) : IntegrableOn (g · ω) (Ioc ⊥ t) (stieltjesMeasureOfMono (W · ω)) :=
    Measure.integrableOn_of_bounded (stieltjesMeasureOfMono_Ioc_ne_top _ _ _)
      (hg_path ω).aestronglyMeasurable (ae_of_all _ (hg_le · ω))
  refine ⟨_, hg.setIntegral_stieltjesMeasureOfMono hW hW_mono hW_rc ⊥, by ext; simp,
    fun ω ↦ isRightContinuous_integral_Ioc (hg_int ω),
    fun ω a b _ _ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVariationOn.mono _ (inter_subset_right.trans Icc_subset_Iic_self)).trans
        (hg_int ω b).eVariationOn_integral_Ioc_le),
    ?_, h_mart⟩
  rw [← doleansMeasureOfMono_variationProcess_univ hA hA_rc hA_bv,
    hVW' univ (@MeasurableSet.univ _ 𝓕.predictable),
    Measure.doleansMeasureOfMono_univ_eq_lintegral_eVariationOn
      (fun t ↦ ((hW.stronglyAdapted t).mono (𝓕.le t)).measurable) hW_mono hW_rc]
  refine lintegral_mono fun ω ↦ (eVariationOn_integral_Ioc_le_lintegral
    fun t ↦ (hg_int ω t).aestronglyMeasurable).trans ?_
  -- the density is bounded by `1`, and the mass of the Stieltjes measure is the variation of `W`
  rw [← (hW_mono ω).stieltjesMeasureOfMono_univ_eq_eVariationOn (hW_rc ω), ← lintegral_one]
  exact (setLIntegral_le_lintegral _ _).trans
    (lintegral_mono fun s ↦ by simpa [← ofReal_norm] using hg_le s ω)

end MeasureTheory
