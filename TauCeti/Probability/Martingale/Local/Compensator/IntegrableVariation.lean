/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Probability.Martingale.Local.Compensator.Basic
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Stieltjes.Variation
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Random
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.Predictable.Stieltjes
import TauCeti.Probability.Process.Stieltjes.Integral
import TauCeti.Probability.Process.Stieltjes.VariationProcess
import TauCeti.Probability.Process.Stieltjes.VectorMeasure

/-!
# Predictable compensators of processes of integrable variation in Banach spaces

Let `A` be a strongly adapted process of integrable variation (`TauCeti.HasIntegrableVariation`),
with values in a Banach space `F` with the Radon–Nikodým property. Its variation process
`V = TauCeti.variationProcess A ⊥` is a real nondecreasing process. This file constructs a
predictable compensator of `A` as follows: if `W` is a predictable nondecreasing right-continuous
process such that `V - W` is a martingale, then there is a predictable process `g` with `‖g‖ ≤ 1`
such that `A - A ⊥ - ∫ g dW` is a martingale.

More generally, there is such a `g` with `A - A ⊥ - ∫ g dW` a martingale whenever `W` is an
adapted nondecreasing right-continuous process whose Doléans measure is finite and dominates that of
`V` on predictable sets. If the two Doléans measures agree on predictable sets and `W` is
predictable, then `∫ g dW` is a predictable compensator of `A`. If the variation process `V` is
itself predictable, one can take `W = V`.

The time index is a linear order with a bottom element, a second-countable order topology and
compact closed intervals. It may have gaps, as `ℕ` has. The filtration is σ-finite for `P`, and need
not be complete or right-continuous.

The process `g` is a predictable density: its integral over a predictable set `S` for the Doléans
measure of `W` is the expectation of the mass which the Stieltjes vector measure of the path of `A`
gives to the section of `S`. For the existence of this density `A` need not be adapted: it is enough
that its values are strongly measurable. Moreover, for the density and for the martingale property
of `A - A ⊥ - ∫ g dW`, the Radon–Nikodým property of `F` is only needed with respect to the
restriction of the Doléans measure of `W` to the predictable sets.

## Main statements

* `TauCeti.HasIntegrableVariation.exists_setIntegral_doleansMeasureOfMono_eq`: existence of the
  predictable density `g`, characterized by its integrals over the predictable sets.
* `MeasureTheory.StronglyAdapted.martingale_sub_bot_sub_setIntegral_stieltjesMeasureOfMono`:
  `A - A ⊥ - ∫ g dW` is a martingale if `g` is a bounded progressive process whose expected
  integrals against `dW` on the predictable rectangles are those of the increments of `A`.
* `MeasureTheory.StronglyAdapted.exists_martingale_sub_bot_sub_setIntegral_stieltjesMeasureOfMono`:
  for an adapted `W`, a process `g` such that `A - A ⊥ - ∫ g dW` is a martingale.
* `MeasureTheory.StronglyAdapted.exists_isPredictableCompensator_of_doleansMeasureOfMono_eq`:
  existence of a predictable compensator `C` of `A`, in the sense of
  `ProbabilityTheory.IsPredictableCompensator`, given a predictable nondecreasing right-continuous
  `W` whose Doléans measure agrees on predictable sets with that of the variation process `V` of
  `A`. The process `C` has integrable variation, its expected total variation is at most that of
  `A`, and `A - A ⊥ - C` is a martingale.
* `MeasureTheory.StronglyAdapted.exists_isPredictableCompensator_martingale_sub_bot_sub`: the same
  conclusion if `V - W` is a martingale.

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

open ProbabilityTheory Set TauCeti

namespace MeasureTheory

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup F]
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A : ι → Ω → F} {W : ι → Ω → ℝ}

/-- If the Doléans measure of `W` agrees on predictable sets with that of the variation process of a
process of integrable variation, then it is finite. -/
private lemma isFiniteMeasure_doleansMeasureOfMono (hA_var : HasIntegrableVariation A P)
    (hVW : ∀ S, MeasurableSet[𝓕.predictable] S →
      P.doleansMeasureOfMono (variationProcess A ⊥) S = P.doleansMeasureOfMono W S) :
    IsFiniteMeasure (P.doleansMeasureOfMono W) := by
  have := hA_var.isFiniteMeasure_doleansMeasureOfMono_variationProcess ⊥
  exact ⟨by
    rw [← hVW univ (@MeasurableSet.univ _ 𝓕.predictable)]
    exact measure_lt_top _ _⟩

/-! ### Predictable densities -/

variable [NormedSpace ℝ F]

/-- The predictable density of the average of a measurable family `ν` of vector measures dominated
by the Stieltjes measures of the paths of the variation process of `A`. -/
private lemma exists_predictable_density_average [SFinite P]
    [IsFiniteMeasure (P.doleansMeasureOfMono W)]
    (hF : @HasRNPWith (ι × Ω) 𝓕.predictable F _ _
      ((P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod))
    (hA : ∀ t, StronglyMeasurable (A t)) (hA_var : HasFiniteVariation A)
    (hVW : ∀ S, MeasurableSet[𝓕.predictable] S →
      P.doleansMeasureOfMono (variationProcess A ⊥) S ≤ P.doleansMeasureOfMono W S)
    {ν : Ω → VectorMeasure ι F} (hν_meas : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ ν ω s)
    (hν_le : ∀ ω s, ‖ν ω s‖ₑ ≤ stieltjesMeasureOfMono (variationProcess A ⊥ · ω) s) :
    ∃ g : ι → Ω → F, IsStronglyPredictable 𝓕 g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      ∀ S, MeasurableSet[𝓕.predictable] S →
        ∫ p in S, g p.1 p.2 ∂P.doleansMeasureOfMono W
          = ∫ ω, ν ω ((fun t ↦ (t, ω)) ⁻¹' S) ∂P := by
  have hV_meas := hA_var.measurable_stieltjesMeasureOfMono_variationProcess hA ⊥
  obtain ⟨g, hg, hg_le, hgν⟩ :=
    HasRNPWith.exists_setIntegral_eq_integral_preimage_prodMk_right_inter (P := P) hν_meas
    (κ := stieltjesKernelOfMono (variationProcess A ⊥))
    (ae_of_all P fun ω s _ ↦ by
      rw [stieltjesKernelOfMono_apply hV_meas]
      exact hν_le ω s)
    𝓕.predictable_le_prod (ρ := P.doleansMeasureOfMono W) (R := univ)
    .univ (fun S hS ↦ by
      rw [inter_univ]
      refine le_trans ?_ (hVW S hS)
      rw [Measure.doleansMeasureOfMono_apply hV_meas (𝓕.predictable_le_prod S hS)]
      simp only [stieltjesKernelOfMono_apply hV_meas, le_refl])
    (by rwa [Measure.restrict_univ])
  exact ⟨fun t ω ↦ g (t, ω), .of_stronglyMeasurable_uncurry hg, fun t ω ↦ hg_le _,
    fun S hS ↦ by simpa only [inter_univ] using hgν S hS⟩

/-- **Predictable density with respect to the variation.** Let `P` be s-finite and `A` be a process
of integrable variation with strongly measurable values, in a Banach space. It need not be adapted.
Let `W` be a process whose Doléans measure is finite and dominates on predictable sets that of the
variation process of `A`, for instance the variation process itself. Assume that the space has the
Radon–Nikodým property with respect to the Doléans measure of `W` on the predictable σ-algebra, as a
space with the Radon–Nikodým property does (`TauCeti.HasRNP.hasRNPWith`). For almost every `ω`, let
`μ ω` be the Stieltjes vector measure of the path of `A`, as in
`MeasureTheory.exists_randomVectorMeasure_eq_stieltjesMeasure`. Then there is a predictable process
`g` with `‖g‖ ≤ 1` whose integral over every predictable set `S` for the Doléans measure of `W` is
the expectation of the mass given by `μ ω` to the section of `S` at `ω`. -/
theorem _root_.TauCeti.HasIntegrableVariation.exists_setIntegral_doleansMeasureOfMono_eq
    [SFinite P] [CompleteSpace F] [IsFiniteMeasure (P.doleansMeasureOfMono W)]
    (hA_var : HasIntegrableVariation A P)
    (hF : @HasRNPWith (ι × Ω) 𝓕.predictable F _ _
      ((P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod))
    (hA : ∀ t, StronglyMeasurable (A t))
    (hVW : ∀ S, MeasurableSet[𝓕.predictable] S →
      P.doleansMeasureOfMono (variationProcess A ⊥) S ≤ P.doleansMeasureOfMono W S)
    {μ : Ω → VectorMeasure ι F}
    (hμ : ∀ᵐ ω ∂P, ∀ h : BoundedVariationOn (A · ω) univ, μ ω = h.stieltjesMeasure) :
    ∃ g : ι → Ω → F, IsStronglyPredictable 𝓕 g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      ∀ S, MeasurableSet[𝓕.predictable] S →
        ∫ p in S, g p.1 p.2 ∂P.doleansMeasureOfMono W
          = ∫ ω, μ ω ((fun t ↦ (t, ω)) ⁻¹' S) ∂P := by
  have hA_fin := hA_var.ae_boundedVariationOn fun t ↦ (hA t).aestronglyMeasurable
  -- `g` is the density of the average of a measurable version `ν` of `μ`
  obtain ⟨ν, hν_meas, hν_le, hν⟩ := exists_randomVectorMeasure_eq_stieltjesMeasure hA
    hA_var.hasFiniteVariation.isRightContinuous
  obtain ⟨g, hg, hg_le, hgν⟩ := exists_predictable_density_average hF hA
    hA_var.hasFiniteVariation hVW (fun s _ ↦ hν_meas s) fun ω ↦ hν_le ω ⊥
  refine ⟨g, hg, hg_le, fun S hS ↦ (hgν S hS).trans (integral_congr_ae ?_)⟩
  filter_upwards [hA_fin, hμ] with ω h hμω
  rw [hν ω h, hμω h]

/-- The density of `TauCeti.HasIntegrableVariation.exists_setIntegral_doleansMeasureOfMono_eq`, with
its integrals over the predictable rectangles. -/
private lemma exists_predictable_density [SFinite P] [CompleteSpace F]
    [IsFiniteMeasure (P.doleansMeasureOfMono W)]
    (hF : @HasRNPWith (ι × Ω) 𝓕.predictable F _ _
      ((P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod))
    (hA : ∀ t, StronglyMeasurable (A t)) (hA_var : HasIntegrableVariation A P)
    (hW_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (W · ω))
    (hVW : ∀ S, MeasurableSet[𝓕.predictable] S →
      P.doleansMeasureOfMono (variationProcess A ⊥) S ≤ P.doleansMeasureOfMono W S) :
    ∃ g : ι → Ω → F, IsStronglyPredictable 𝓕 g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      ∀ s t, s ≤ t → ∀ G, MeasurableSet[𝓕 s] G →
        ∫ ω in G, ∫ u in Ioc s t, g u ω ∂stieltjesMeasureOfMono (W · ω) ∂P
          = ∫ ω in G, (A t ω - A s ω) ∂P := by
  have hA_rc := hA_var.hasFiniteVariation.isRightContinuous
  have hA_fin := hA_var.ae_boundedVariationOn fun t ↦ (hA t).aestronglyMeasurable
  obtain ⟨ν, hν_meas, hν_le, hν⟩ := exists_randomVectorMeasure_eq_stieltjesMeasure hA hA_rc
  obtain ⟨g, hg, hg_le, hgν⟩ := exists_predictable_density_average hF hA
    hA_var.hasFiniteVariation hVW (fun s _ ↦ hν_meas s) fun ω ↦ hν_le ω ⊥
  refine ⟨g, hg, hg_le, fun s t hst G hG ↦ ?_⟩
  have hG' : MeasurableSet G := 𝓕.le s G hG
  have h_eq := hgν _ (measurableSet_predictable_Ioc_prod s t hG)
  rw [Measure.setIntegral_doleansMeasureOfMono (f := fun p ↦ g p.1 p.2) hW_meas
    (measurableSet_Ioc.prod hG') (Integrable.of_bound
      (hg.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ hg_le p.1 p.2)).integrableOn] at h_eq
  -- the sections of the rectangle are `(s, t]` on `G` and empty outside `G`
  rw [← integral_indicator hG', ← integral_indicator hG']
  refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans
    (h_eq.trans (integral_congr_ae (hA_fin.mono fun ω h ↦ ?_)))
  · by_cases hω : ω ∈ G <;> simp [hω]
  · by_cases hω : ω ∈ G
    · simp [hω, hν ω h, h.stieltjesMeasure_Ioc_of_isRightContinuous (hA_rc ω) hst]
    · simp [hω]

/-! ### Compensators -/

variable [SigmaFiniteFiltration P 𝓕]

/-- Let `A` be a strongly adapted process with integrable increments from `⊥`, in a Banach space,
and let `W` be an adapted process with nondecreasing right-continuous paths and integrable
increments from `⊥`. Let `g` be a bounded strongly progressive process, for instance a predictable
one, such that, for all `s ≤ t` and every `G` known at time `s`, the expectations over `G` of
`∫_{(s, t]} g dW` and of `A t - A s` agree.
Then `A - A ⊥ - ∫ g dW` is a martingale. -/
theorem StronglyAdapted.martingale_sub_bot_sub_setIntegral_stieltjesMeasureOfMono [CompleteSpace F]
    (hA : StronglyAdapted 𝓕 A) (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hW : Adapted 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hW_int : ∀ t, Integrable (fun ω ↦ W t ω - W ⊥ ω) P)
    {g : ι → Ω → F} (hg : IsStronglyProgressive 𝓕 g) {C : ℝ} (hg_le : ∀ t ω, ‖g t ω‖ ≤ C)
    (hgA : ∀ s t, s ≤ t → ∀ G, MeasurableSet[𝓕 s] G →
      ∫ ω in G, ∫ u in Ioc s t, g u ω ∂stieltjesMeasureOfMono (W · ω) ∂P
        = ∫ ω in G, (A t ω - A s ω) ∂P) :
    Martingale (fun t ω ↦ A t ω - A ⊥ ω
      - ∫ s in Ioc ⊥ t, g s ω ∂stieltjesMeasureOfMono (W · ω)) 𝓕 P := by
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hW_t (t : ι) : Measurable (W t) := (hW t).mono (𝓕.le t) le_rfl
  have hC_int (t : ι) :
      Integrable (fun ω ↦ ∫ s in Ioc ⊥ t, g s ω ∂stieltjesMeasureOfMono (W · ω)) P :=
    Measure.integrable_setIntegral_Ioc_stieltjesMeasureOfMono hW_t hW_mono hW_rc (hW_int t)
      hg.stronglyMeasurable_uncurry.aestronglyMeasurable (ae_of_all _ fun p ↦ hg_le p.1 p.2)
  have hg_path (ω : Ω) : StronglyMeasurable (g · ω) :=
    hg.stronglyMeasurable_uncurry.comp_measurable measurable_prodMk_right
  refine (StronglyAdapted.martingale_iff_setIntegral_eq (fun t ↦ ((hA t).sub
      ((hA ⊥).mono (𝓕.mono bot_le))).sub
        ((hg.setIntegral_stieltjesMeasureOfMono hW hW_mono hW_rc ⊥).stronglyAdapted t))
      fun t ↦ (hA_int t).sub (hC_int t)).2 fun s t hst G hG ↦ ?_
  -- on `G`, the expected increments of `A` and of `∫ g dW` agree
  have h_eq := hgA s t hst G hG
  have h_sub (ω : Ω) := eq_sub_of_add_eq' (setIntegral_Ioc_add_setIntegral_Ioc
    (f := (g · ω)) bot_le hst
    (Measure.integrableOn_of_bounded (stieltjesMeasureOfMono_Ioc_ne_top (W · ω) ⊥ t)
      (hg_path ω).aestronglyMeasurable (ae_of_all _ (hg_le · ω))))
  simp only [h_sub] at h_eq
  rw [integral_sub (hC_int t).integrableOn (hC_int s).integrableOn] at h_eq
  have h_eq' : ∫ ω in G, (A t ω - A s ω) ∂P
      = ∫ ω in G, (A t ω - A ⊥ ω) ∂P - ∫ ω in G, (A s ω - A ⊥ ω) ∂P := by
    simp only [← integral_sub (hA_int t).integrableOn (hA_int s).integrableOn,
      sub_sub_sub_cancel_right]
  simp only [Pi.sub_apply]
  rw [integral_sub (hA_int s).integrableOn (hC_int s).integrableOn,
    integral_sub (hA_int t).integrableOn (hC_int t).integrableOn, sub_eq_sub_iff_sub_eq_sub]
  simpa only [neg_sub] using congrArg Neg.neg (h_eq.trans h_eq').symm

/-- **Predictable density with respect to an increasing process.** Let `A` be a strongly adapted
process of integrable variation, with values in a Banach space. Let `W` be an adapted process with
nondecreasing right-continuous paths, whose Doléans measure is finite and dominates on predictable
sets that of the variation process of `A`. Assume that the space has the Radon–Nikodým property with
respect to the Doléans measure of `W` on the predictable σ-algebra, as a space with the
Radon–Nikodým property does (`TauCeti.HasRNP.hasRNPWith`). Then there is a predictable process `g`
with `‖g‖ ≤ 1` such that `A - A ⊥ - ∫ g dW` is a martingale. The two Doléans measures agree on
predictable sets if `V - W` is a martingale, where `V` is the variation process of `A` from `⊥`
(`MeasureTheory.Martingale.doleansMeasureOfMono_eq`). -/
theorem StronglyAdapted.exists_martingale_sub_bot_sub_setIntegral_stieltjesMeasureOfMono
    [CompleteSpace F] [IsFiniteMeasure (P.doleansMeasureOfMono W)]
    (hF : @HasRNPWith (ι × Ω) 𝓕.predictable F _ _
      ((P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod))
    (hA : StronglyAdapted 𝓕 A) (hA_var : HasIntegrableVariation A P)
    (hW : Adapted 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hVW : ∀ S, MeasurableSet[𝓕.predictable] S →
      P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) S ≤ P.doleansMeasureOfMono W S) :
    ∃ g : ι → Ω → F, IsStronglyPredictable 𝓕 g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      Martingale (fun t ω ↦ A t ω - A ⊥ ω
        - ∫ s in Ioc ⊥ t, g s ω ∂stieltjesMeasureOfMono (W · ω)) 𝓕 P := by
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hW_t (t : ι) : Measurable (W t) := (hW t).mono (𝓕.le t) le_rfl
  have hA_meas (t : ι) : StronglyMeasurable (A t) := (hA t).mono (𝓕.le t)
  obtain ⟨g, hg, hg_le, hgA⟩ := exists_predictable_density hF hA_meas hA_var
    (measurable_stieltjesMeasureOfMono hW_t hW_mono hW_rc) hVW
  exact ⟨g, hg, hg_le, hA.martingale_sub_bot_sub_setIntegral_stieltjesMeasureOfMono
    (fun t ↦ hA_var.integrable_sub ((hA_meas t).sub (hA_meas ⊥)).aestronglyMeasurable)
    hW hW_mono hW_rc
    (fun _ ↦ (Measure.integrable_sub_iff_doleansMeasureOfMono_ne_top hW_t hW_mono hW_rc bot_le).2
      (measure_ne_top _ _))
    hg.isStronglyProgressive hg_le hgA⟩

/-- **Predictable compensators from the Doléans measure of the variation.** Let `A` be a strongly
adapted process of integrable variation, with values in a Banach space. Let `W` be a predictable
process with nondecreasing right-continuous paths, whose Doléans measure agrees on predictable sets
with that of the variation process of `A` from `⊥`. Assume that the space has the Radon–Nikodým
property with respect to the Doléans measure of `W` on the predictable σ-algebra. Then `A` has a
predictable compensator `C`, in the sense of `ProbabilityTheory.IsPredictableCompensator`. Moreover,
`C` has integrable variation, its expected total variation is at most that of `A`, and
`A - A ⊥ - C` is a martingale. -/
theorem StronglyAdapted.exists_isPredictableCompensator_of_doleansMeasureOfMono_eq [CompleteSpace F]
    (hF : @HasRNPWith (ι × Ω) 𝓕.predictable F _ _
      ((P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod))
    (hA : StronglyAdapted 𝓕 A) (hA_var : HasIntegrableVariation A P)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hVW : ∀ S, MeasurableSet[𝓕.predictable] S →
      P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) S = P.doleansMeasureOfMono W S) :
    ∃ C : ι → Ω → F, IsPredictableCompensator A C 𝓕 P ∧ HasIntegrableVariation C P ∧
      ∫⁻ ω, eVariationOn (C · ω) univ ∂P ≤ ∫⁻ ω, eVariationOn (A · ω) univ ∂P ∧
      Martingale (fun t ω ↦ A t ω - A ⊥ ω - C t ω) 𝓕 P := by
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA_fv := hA_var.hasFiniteVariation
  have hA_meas (t : ι) : StronglyMeasurable (A t) := (hA t).mono (𝓕.le t)
  have := isFiniteMeasure_doleansMeasureOfMono hA_var hVW
  obtain ⟨g, hg, hg_le, h_mart⟩ :=
    hA.exists_martingale_sub_bot_sub_setIntegral_stieltjesMeasureOfMono hF hA_var
      hW.stronglyAdapted.adapted hW_mono hW_rc fun S hS ↦ (hVW S hS).le
  have hg_path (ω : Ω) : StronglyMeasurable (g · ω) := hg.stronglyMeasurable_path
  -- `W` has the same expected total variation as `A`
  have hW_eq : ∫⁻ ω, eVariationOn (W · ω) univ ∂P = ∫⁻ ω, eVariationOn (A · ω) univ ∂P := by
    rw [← hA_fv.doleansMeasureOfMono_variationProcess_univ hA_meas ⊥,
      hVW univ (@MeasurableSet.univ _ 𝓕.predictable),
      Measure.doleansMeasureOfMono_univ_eq_lintegral_eVariationOn
        (measurable_stieltjesMeasureOfMono
          (fun t ↦ ((hW.stronglyAdapted t).mono (𝓕.le t)).measurable) hW_mono hW_rc)
        hW_mono hW_rc]
  have hC_var : ∫⁻ ω, eVariationOn
      (fun t ↦ ∫ s in Ioc ⊥ t, g s ω ∂stieltjesMeasureOfMono (W · ω)) univ ∂P
        ≤ ∫⁻ ω, eVariationOn (A · ω) univ ∂P :=
    (lintegral_mono fun ω ↦ (eVariationOn_integral_Ioc_stieltjesMeasureOfMono_le (W · ω) ⊥
      (C := 1) (hg_path ω).aestronglyMeasurable (ae_of_all _ (hg_le · ω))).trans_eq
        (one_mul _)).trans_eq hW_eq
  have hW_var : HasIntegrableVariation W P :=
    ⟨hasFiniteVariation_of_monotone hW_mono hW_rc, hW_eq ▸ hA_var.lintegral_eVariationOn_lt_top⟩
  have hC : HasIntegrableVariation
      (fun t ω ↦ ∫ s in Ioc ⊥ t, g s ω ∂stieltjesMeasureOfMono (W · ω)) P :=
    hW_var.setIntegral_stieltjesMeasureOfMono (C := 1)
      (fun ω ↦ (hg_path ω).aestronglyMeasurable) fun ω ↦ ae_of_all _ (hg_le · ω)
  refine ⟨_, ⟨hg.setIntegral_stieltjesMeasureOfMono hW hW_mono hW_rc ⊥, hC.hasFiniteVariation,
    hC.hasLocallyIntegrableVariation, by ext; simp, ?_⟩, hC, hC_var, h_mart⟩
  -- `A - C` is the martingale `A - A ⊥ - C` plus the initial value of `A`
  have hM := h_mart.isLocalMartingale fun ω ↦
    ((hA_fv.isCadlag ω).sub IsCadlag.const).sub (hC.hasFiniteVariation.isCadlag ω)
  convert hM.add (isLocalMartingale_const_of_stronglyMeasurable (hA ⊥)) using 1
  ext t ω
  simp only [Pi.sub_apply, Pi.add_apply]
  abel

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Predictable compensators in spaces with the Radon–Nikodým property.** Let `A` be a strongly
adapted process of integrable variation, with values in a space with the Radon–Nikodým property.
Let `W` be a predictable process with nondecreasing right-continuous paths such that `V - W` is a
martingale, where `V` is the variation process of `A` from `⊥`. Then `A` has a predictable
compensator `C`, in the sense of `ProbabilityTheory.IsPredictableCompensator`. Moreover, `C` has
integrable variation, its expected total variation is at most that of `A`, and `A - A ⊥ - C` is a
martingale. -/
theorem StronglyAdapted.exists_isPredictableCompensator_martingale_sub_bot_sub (hF : HasRNP F)
    (hA : StronglyAdapted 𝓕 A) (hA_var : HasIntegrableVariation A P)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hVW : Martingale (TauCeti.variationProcess A ⊥ - W) 𝓕 P) :
    ∃ C : ι → Ω → F, IsPredictableCompensator A C 𝓕 P ∧ HasIntegrableVariation C P ∧
      ∫⁻ ω, eVariationOn (C · ω) univ ∂P ≤ ∫⁻ ω, eVariationOn (A · ω) univ ∂P ∧
      Martingale (fun t ω ↦ A t ω - A ⊥ ω - C t ω) 𝓕 P := by
  borelize ι
  have : CompleteSpace F := hF.completeSpace
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA_fv := hA_var.hasFiniteVariation
  have hV_mono (ω : Ω) := (hA_fv.locallyBoundedVariationOn ω).monotone_variationProcess ⊥
  have hV_rc := (hA_fv.variationProcess ⊥).isRightContinuous
  have hA_meas (t : ι) : StronglyMeasurable (A t) := (hA t).mono (𝓕.le t)
  have hV_meas (t : ι) : Measurable (TauCeti.variationProcess A ⊥ t) :=
    TauCeti.measurable_variationProcess (fun s _ ↦ hA_meas s)
      fun ω ↦ (hA_fv.isRightContinuous ω).isRightContinuousOn
  have hV_int (t : ι) : Integrable
      (fun ω ↦ TauCeti.variationProcess A ⊥ t ω - TauCeti.variationProcess A ⊥ ⊥ ω) P :=
    (hA_var.variationProcess ⊥).integrable_sub
      ((hV_meas t).sub (hV_meas ⊥)).aestronglyMeasurable
  have hVW' (S : Set (ι × Ω)) (hS : MeasurableSet[𝓕.predictable] S) :=
    hVW.doleansMeasureOfMono_eq hV_meas hV_mono hV_rc hV_int hW_mono hW_rc hS
  have := isFiniteMeasure_doleansMeasureOfMono hA_var hVW'
  exact hA.exists_isPredictableCompensator_of_doleansMeasureOfMono_eq
    (by let : MeasurableSpace (ι × Ω) := 𝓕.predictable; exact hF.hasRNPWith _)
    hA_var hW hW_mono hW_rc hVW'

end MeasureTheory
