/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.Process.Stieltjes.VectorMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Integral.Bochner.Gluing
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Random
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Stieltjes.Integral
import TauCeti.Probability.Process.StochasticInterval

/-!
# Predictable densities of processes of finite variation

Let `A` be a process of finite variation with values in a Banach space `F` which has the
Radon–Nikodým property, and let `V` be its variation process. On predictable sets the averaged
measure `S ↦ E[∫ 1_S(t, ω) dA_t(ω)]` is dominated by the Doléans measure of `V`, so it has there a
predictable density `g` with `‖g‖ ≤ 1`. When `A` has locally integrable variation, and `W` is an
increasing process with the same Doléans measure as `V` on predictable sets, this gives that
`A - ∫ g dW` is a local martingale.

The main case is that of `W` the compensator of `V`. Then `∫ g dW` is the candidate for the
compensator of `A`; this file does not prove that it is predictable.

## Main statements

* `TauCeti.HasFiniteVariation.exists_isStronglyPredictable_density`: one predictable density on a
  whole sequence of predictable sets of finite Doléans measure, each of them bounded in time.
* `TauCeti.HasLocallyIntegrableVariation.exists_isLocalMartingale_sub_setIntegral`: a predictable
  `g` with `‖g‖ ≤ 1` such that `A - ∫ g dW` is a local martingale.

Neither statement uses the usual conditions on the filtration.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Banach.lean` by Rémy Degenne, declarations
`HasFiniteVariation.exists_isStronglyPredictable_density` and
`HasLocallyIntegrableVariation.exists_isLocalMartingale_sub_stieltjesIntegralProcess`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {𝓕 : Filtration ι mΩ} {A : ι → Ω → F}

/-- **Predictable density with respect to the variation.** Let `A` be a process of finite variation
with strongly measurable values, and let `ρ` be the Doléans measure of its variation process. Let
`R n` be predictable sets of finite `ρ`-measure, with `R n` contained in `Iic (T n) × Ω`. Assume
that the value space has the Radon–Nikodým property with respect to `ρ` on the predictable
σ-algebra, as a space with the Radon–Nikodým property does (`TauCeti.HasRNP.hasRNPWith`). Then there
is a single predictable process `g` with `‖g‖ ≤ 1` whose integral for `ρ` over a predictable
`S ⊆ R n` is the expectation of the mass which `dA` up to `T n` gives to the section of `S`. -/
theorem HasFiniteVariation.exists_isStronglyPredictable_density [SFinite P]
    (hA_var : HasFiniteVariation A) (hA : ∀ t, StronglyMeasurable (A t))
    (hF : @HasRNPWith (ι × Ω) 𝓕.predictable F _ _
      ((P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥)).trim 𝓕.predictable_le_prod))
    {R : ℕ → Set (ι × Ω)} (hR : ∀ n, MeasurableSet[𝓕.predictable] (R n)) {T : ℕ → ι}
    (hRT : ∀ n, R n ⊆ Iic (T n) ×ˢ univ)
    (hR_fin : ∀ n, P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) (R n) ≠ ∞) :
    ∃ g : ι → Ω → F, IsStronglyPredictable 𝓕 g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      ∀ n S, MeasurableSet[𝓕.predictable] S → S ⊆ R n →
        ∫ p in S, g p.1 p.2 ∂P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥)
          = ∫ ω, stieltjesMeasureIic (A · ω) (T n) ((fun t ↦ (t, ω)) ⁻¹' S) ∂P := by
  have hm := 𝓕.predictable_le_prod
  have hV_meas := hA_var.measurable_stieltjesMeasureOfMono_variationProcess hA
  set ρ := P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) with hρ
  -- the Stieltjes measures of the paths of the variation process dominate those of `A`
  have hdom (n : ℕ) (ω : Ω) (s : Set ι) (_ : MeasurableSet s) :
      ‖stieltjesMeasureIic (A · ω) (T n) s‖ₑ
        ≤ stieltjesKernelOfMono (TauCeti.variationProcess A ⊥) ω s := by
    rw [stieltjesKernelOfMono_apply hV_meas]
    refine (VectorMeasure.eNorm_measure_le_variation _ _).trans ?_
    rw [(hA_var.locallyBoundedVariationOn ω).variation_stieltjesMeasureIic_eq_restrict
      (hA_var.isRightContinuous ω) (T n) ⊥]
    exact Measure.restrict_le_self _
  have hsec (S : Set (ι × Ω)) (hS : MeasurableSet S) : ρ S =
      ∫⁻ ω, stieltjesKernelOfMono (TauCeti.variationProcess A ⊥) ω ((fun t ↦ (t, ω)) ⁻¹' S) ∂P := by
    rw [hρ, Measure.doleansMeasureOfMono_apply hV_meas hS]
    simp only [stieltjesKernelOfMono_apply hV_meas]
  -- a density on each `R n`, by the Radon–Nikodým property
  have hdensity (n : ℕ) : ∃ g : ι × Ω → F, StronglyMeasurable[𝓕.predictable] g ∧
      (∀ p, ‖g p‖ ≤ 1) ∧ ∀ S, MeasurableSet[𝓕.predictable] S → S ⊆ R n →
        ∫ p in S, g p ∂ρ
          = ∫ ω, stieltjesMeasureIic (A · ω) (T n) ((fun t ↦ (t, ω)) ⁻¹' S) ∂P :=
    HasRNPWith.exists_setIntegral_eq_integral_preimage_prodMk_right (P := P)
      (fun s _ ↦ stronglyMeasurable_stieltjesMeasureIic_apply hA
        hA_var.locallyBoundedVariationOn (T n) s)
      (ae_of_all _ (hdom n)) hm (hR n) (hR_fin n)
      (fun S hS _ ↦ (hsec S (hm S hS)).ge)
      (by
        rw [← restrict_trim hm _ (hR n)]
        let : MeasurableSpace (ι × Ω) := 𝓕.predictable
        exact hF.restrict (hR n))
  choose g hg hg_le hgρ using hdensity
  -- the densities have compatible integrals, so they can be glued
  obtain ⟨f, hf, hf_val, hf_int⟩ := exists_stronglyMeasurable_forall_setIntegral_eq
    (mα := 𝓕.predictable) (μ := ρ.trim hm) hR hg
    (fun n ↦ .of_bound (by rw [trim_measurableSet_eq hm (hR n)]; exact (hR_fin n).lt_top)
      (hg n).aestronglyMeasurable 1 (ae_of_all _ (hg_le n)))
    fun j n S hS hSj hSn ↦ by
      rw [← setIntegral_trim hm (hg j) hS, ← setIntegral_trim hm (hg n) hS, hgρ j S hS hSj,
        hgρ n S hS hSn]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      exact (hA_var.locallyBoundedVariationOn ω).stieltjesMeasureIic_eq_of_subset
        (hA_var.isRightContinuous ω)
        (fun t ht ↦ (hRT j (hSj ht)).1) fun t ht ↦ (hRT n (hSn ht)).1
  refine ⟨fun t ω ↦ f (t, ω), .of_stronglyMeasurable_uncurry hf, fun t ω ↦ ?_,
    fun n S hS hSR ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hf_val (t, ω)
    change ‖f (t, ω)‖ ≤ 1
    rw [hn]
    exact hg_le n _
  · rw [setIntegral_trim hm hf hS, (hf_int n).2 S hS hSR, ← setIntegral_trim hm (hg n) hS,
      hgρ n S hS hSR]

/-- The process `A - A ⊥ - ∫ g dW`, where the integral is over `(⊥, t]`. -/
private noncomputable def subIntegral (A : ι → Ω → F) (g : ι → Ω → F) (W : ι → Ω → ℝ) :
    ι → Ω → F :=
  fun t ω ↦ A t ω - A ⊥ ω - ∫ u in Ioc ⊥ t, g u ω ∂stieltjesMeasureOfMono (W · ω)

omit [CompactIccSpace ι] [CompleteSpace F] in
private lemma subIntegral_bot (g : ι → Ω → F) (W : ι → Ω → ℝ) (ω : Ω) :
    subIntegral A g W ⊥ ω = 0 := by
  simp [subIntegral]

omit [CompactIccSpace ι] [CompleteSpace F] in
/-- The paths of `A - A ⊥ - ∫ g dW` stopped at `τ` vanish at `⊥`. -/
private lemma stopIndicator_subIntegral_bot (g : ι → Ω → F) (W : ι → Ω → ℝ) (τ : Ω → WithTop ι)
    (ω : Ω) : stopIndicator τ (subIntegral A g W) ⊥ ω = 0 := by
  rw [stopIndicator_apply]
  split_ifs with hbot
  · rw [min_eq_left (show ((⊥ : ι) : WithTop ι) ≤ τ ω from WithTop.coe_bot (α := ι) ▸ bot_le)]
    exact subIntegral_bot g W ω
  · rfl

/-- The increments of the stopped process `A - A ⊥ - ∫ g dW` over `(s, t]` are given by the masses
of the sections of `(s, t] ∩ [[⊥, τ]]`, for the measure `dA` up to `t` and for `g dW`. -/
private lemma stopIndicator_subIntegral_sub {g : ι → Ω → F} {W : ι → Ω → ℝ} {τ : Ω → WithTop ι}
    {ω : Ω} (hA : LocallyBoundedVariationOn (A · ω) univ) (hA_rc : IsRightContinuous (A · ω))
    (hg : ∀ r, IntegrableOn (g · ω) (Ioc ⊥ r) (stieltjesMeasureOfMono (W · ω))) {s t : ι}
    (hst : s ≤ t) :
    stopIndicator τ (subIntegral A g W) t ω - stopIndicator τ (subIntegral A g W) s ω
      = stieltjesMeasureIic (A · ω) t
            ((fun u ↦ (u, ω)) ⁻¹' (Ioc s t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2}))
        - ∫ u in (fun u ↦ (u, ω)) ⁻¹' (Ioc s t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2}),
            g u ω ∂stieltjesMeasureOfMono (W · ω) := by
  -- `b r` is the smaller of `r` and `τ ω`
  have hex (r : ι) : ∃ b : ι, min (r : WithTop ι) (τ ω) = b := by
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (r : WithTop ι) (τ ω)))
    exact ⟨b, hb.symm⟩
  choose b hb using hex
  have hN (r : ι) : stopIndicator τ (subIntegral A g W) r ω = subIntegral A g W (b r) ω := by
    rw [stopIndicator_apply]
    split_ifs with hbot
    · rw [hb r]
      rfl
    · have hb_bot : b r = ⊥ := by simpa [le_bot_iff.1 (not_lt.1 hbot), eq_comm] using hb r
      rw [hb_bot, subIntegral_bot]
  have hbst : b s ≤ b t := WithTop.coe_le_coe.1 <| by
    rw [← hb, ← hb]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)
  have hbt : b t ≤ t := WithTop.coe_le_coe.1 (hb t ▸ min_le_left _ _)
  have hsec : (fun u ↦ (u, ω)) ⁻¹' (Ioc s t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2})
      = Ioc (b s) (b t) := by
    ext u
    have hlt : b s < u ↔ min (s : WithTop ι) (τ ω) < u := by rw [hb, WithTop.coe_lt_coe]
    have hle : u ≤ b t ↔ (u : WithTop ι) ≤ min (t : WithTop ι) (τ ω) := by
      rw [hb, WithTop.coe_le_coe]
    simp only [preimage_inter, mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_univ, and_true,
      mem_ofPred_eq]
    rw [hlt, hle, min_lt_iff, le_min_iff, WithTop.coe_lt_coe, WithTop.coe_le_coe]
    exact ⟨fun h ↦ ⟨.inl h.1.1, h.1.2, h.2⟩,
      fun h ↦ ⟨⟨h.1.resolve_right h.2.2.not_gt, h.2.1⟩, h.2.2⟩⟩
  have hsplit : ∫ u in Ioc ⊥ (b t), g u ω ∂stieltjesMeasureOfMono (W · ω)
      = (∫ u in Ioc ⊥ (b s), g u ω ∂stieltjesMeasureOfMono (W · ω))
        + ∫ u in Ioc (b s) (b t), g u ω ∂stieltjesMeasureOfMono (W · ω) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hg _)
        ((hg (b t)).mono_set (Ioc_subset_Ioc_left bot_le)),
      Ioc_union_Ioc_eq_Ioc bot_le hbst]
  rw [hN, hN, hsec, hA.stieltjesMeasureIic_Ioc hA_rc hbst, min_eq_left hbt,
    min_eq_left (hbst.trans hbt)]
  simp only [subIntegral, hsplit]
  abel

/-- A random variable given pathwise by the masses of the sections of a set `C` of finite Doléans
measure, for `dA` up to `t` and for `g dW` with `‖g‖ ≤ 1`, is integrable. -/
private lemma integrable_of_eq_stieltjesMeasureIic_sub (hA_var : HasFiniteVariation A)
    (hA : ∀ t, StronglyMeasurable (A t)) {W : ι → Ω → ℝ}
    (hW_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (W · ω)) {g : ι → Ω → F}
    (hg_le : ∀ t ω, ‖g t ω‖ ≤ 1) [SFinite P] {C : Set (ι × Ω)} (hC : MeasurableSet C)
    (hVC : P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) C ≠ ∞)
    (hWC : P.doleansMeasureOfMono W C ≠ ∞) {Y : Ω → F} (hY : AEStronglyMeasurable Y P) {t : ι}
    (hYC : ∀ ω, Y ω = stieltjesMeasureIic (A · ω) t ((fun u ↦ (u, ω)) ⁻¹' C)
      - ∫ u in (fun u ↦ (u, ω)) ⁻¹' C, g u ω ∂stieltjesMeasureOfMono (W · ω)) :
    Integrable Y P := by
  have hV_meas := hA_var.measurable_stieltjesMeasureOfMono_variationProcess hA
  have hbound (ω : Ω) : ‖Y ω‖ₑ
      ≤ stieltjesMeasureOfMono (TauCeti.variationProcess A ⊥ · ω) ((fun u ↦ (u, ω)) ⁻¹' C)
        + stieltjesMeasureOfMono (W · ω) ((fun u ↦ (u, ω)) ⁻¹' C) := by
    rw [hYC]
    refine eNorm_sub_le.trans (add_le_add ?_ ?_)
    · refine (VectorMeasure.eNorm_measure_le_variation _ _).trans ?_
      rw [(hA_var.locallyBoundedVariationOn ω).variation_stieltjesMeasureIic_eq_restrict
        (hA_var.isRightContinuous ω) t ⊥]
      exact Measure.restrict_le_self _
    · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine (lintegral_mono fun u ↦ ?_).trans (setLIntegral_one _).le
      simpa [← ofReal_norm] using hg_le u ω
  refine ⟨hY, (lintegral_mono hbound).trans_lt ?_⟩
  rw [lintegral_add_left, ← Measure.doleansMeasureOfMono_apply hV_meas hC,
    ← Measure.doleansMeasureOfMono_apply hW_meas hC]
  · exact ENNReal.add_lt_top.2 ⟨hVC.lt_top, hWC.lt_top⟩
  · simp only [← stieltjesKernelOfMono_apply hV_meas]
    exact Kernel.measurable_kernel_prodMk_left (measurable_swap hC)

/-- A random variable given pathwise by the masses of the sections of `S`, for `dA` up to `t` and
for `g dW`, has expectation `0`, if `g` is a density of `dA` on `S` with respect to a measure which
is the Doléans measure of `W` on predictable sets. -/
private lemma integral_eq_zero_of_eq_stieltjesMeasureIic_sub {W : ι → Ω → ℝ}
    (hW_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (W · ω)) [SFinite P]
    {ρ : Measure (ι × Ω)}
    (hWρ : (P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod
      = ρ.trim 𝓕.predictable_le_prod)
    {g : ι → Ω → F} (hg : IsStronglyPredictable 𝓕 g) {S : Set (ι × Ω)}
    (hS : MeasurableSet[𝓕.predictable] S)
    (hgS : IntegrableOn (fun p : ι × Ω ↦ g p.1 p.2) S (P.doleansMeasureOfMono W)) {t : ι}
    (hgA : ∫ p in S, g p.1 p.2 ∂ρ
      = ∫ ω, stieltjesMeasureIic (A · ω) t ((fun u ↦ (u, ω)) ⁻¹' S) ∂P)
    {Y : Ω → F} (hY : Integrable Y P)
    (hYS : ∀ ω, Y ω = stieltjesMeasureIic (A · ω) t ((fun u ↦ (u, ω)) ⁻¹' S)
      - ∫ u in (fun u ↦ (u, ω)) ⁻¹' S, g u ω ∂stieltjesMeasureOfMono (W · ω)) :
    ∫ ω, Y ω ∂P = 0 := by
  have hm := 𝓕.predictable_le_prod
  have hgm : StronglyMeasurable[𝓕.predictable] fun p : ι × Ω ↦ g p.1 p.2 :=
    hg.stronglyMeasurable_uncurry
  have hC_int := hgS.integrable_setIntegral_doleansMeasureOfMono hW_meas (hm S hS)
  have hA_int : Integrable
      (fun ω ↦ stieltjesMeasureIic (A · ω) t ((fun u ↦ (u, ω)) ⁻¹' S)) P :=
    (hY.add hC_int).congr (ae_of_all _ fun ω ↦ by simp [hYS ω])
  rw [funext hYS, integral_sub hA_int hC_int, ← hgA,
    ← Measure.setIntegral_doleansMeasureOfMono hW_meas (hm S hS) hgS, setIntegral_trim hm hgm hS,
    setIntegral_trim hm hgm hS, hWρ, sub_self]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- A predictable process `g` with `‖g‖ ≤ 1` is integrable over `(⊥, t]` for `dW`. -/
private lemma integrableOn_Ioc_of_norm_le {g : ι → Ω → F} (hg : IsStronglyPredictable 𝓕 g)
    (hg_le : ∀ t ω, ‖g t ω‖ ≤ 1) (W : ι → Ω → ℝ) (ω : Ω) (t : ι) :
    IntegrableOn (g · ω) (Ioc ⊥ t) (stieltjesMeasureOfMono (W · ω)) :=
  .of_bound measure_Ioc_lt_top
    ((hg.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ hg_le u ω)

/-- The stopped process `A - A ⊥ - ∫ g dW` is integrable, if the variation of `A` up to `τ` has
finite expectation and `dW` has before `τ` the same Doléans measure as `dV` on predictable sets. -/
private lemma integrable_stopIndicator_subIntegral [SigmaFinite P] (hA_var : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) {W : ι → Ω → ℝ}
    (hW_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (W · ω)) {g : ι → Ω → F}
    (hg : IsStronglyPredictable 𝓕 g) (hg_le : ∀ t ω, ‖g t ω‖ ≤ 1) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ)
    (hfin : ∀ (t : ι) (C : Set (ι × Ω)), MeasurableSet[𝓕.predictable] C →
      C ⊆ Ioc ⊥ t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2} →
      P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) C ≠ ∞ ∧
        P.doleansMeasureOfMono W C ≠ ∞)
    {t : ι} (hN : AEStronglyMeasurable (stopIndicator τ (subIntegral A g W) t) P) :
    Integrable (stopIndicator τ (subIntegral A g W) t) P := by
  have hJ : MeasurableSet[𝓕.predictable]
      (Ioc ⊥ t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2}) :=
    (measurableSet_predictable_Ioc_prod _ _ .univ).inter hτ.measurableSet_predictable_ge
  have hJ_fin := hfin t _ hJ subset_rfl
  refine integrable_of_eq_stieltjesMeasureIic_sub hA_var (fun r ↦ (hA r).mono (𝓕.le r)) hW_meas
    hg_le (𝓕.predictable_le_prod _ hJ) hJ_fin.1 hJ_fin.2 hN (t := t) fun ω ↦ ?_
  rw [← stopIndicator_subIntegral_sub (hA_var.locallyBoundedVariationOn ω)
    (hA_var.isRightContinuous ω) (integrableOn_Ioc_of_norm_le hg hg_le W ω) bot_le,
    stopIndicator_subIntegral_bot, sub_zero]

/-- The stopped process `A - A ⊥ - ∫ g dW` has the same integral at the times `s ≤ t` over every
event known at time `s`, if `g` is a density of `dA` with respect to `dV` before `τ`. -/
private lemma setIntegral_stopIndicator_subIntegral_eq [SigmaFinite P]
    (hA_var : HasFiniteVariation A) {W : ι → Ω → ℝ}
    (hW_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (W · ω))
    (hWA : (P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥)).trim 𝓕.predictable_le_prod)
    {g : ι → Ω → F} (hg : IsStronglyPredictable 𝓕 g) (hg_le : ∀ t ω, ‖g t ω‖ ≤ 1)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hfin : ∀ (t : ι) (C : Set (ι × Ω)), MeasurableSet[𝓕.predictable] C →
      C ⊆ Ioc ⊥ t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2} →
      P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) C ≠ ∞ ∧
        P.doleansMeasureOfMono W C ≠ ∞)
    (hgA : ∀ (t : ι) (S : Set (ι × Ω)), MeasurableSet[𝓕.predictable] S → (∀ p ∈ S, p.1 ∈ Ioc ⊥ t) →
      (∀ p ∈ S, (p.1 : WithTop ι) ≤ τ p.2) →
      ∫ p in S, g p.1 p.2 ∂P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥)
        = ∫ ω, stieltjesMeasureIic (A · ω) t ((fun u ↦ (u, ω)) ⁻¹' S) ∂P)
    (hint : ∀ t, Integrable (stopIndicator τ (subIntegral A g W) t) P) {s t : ι} (hst : s ≤ t)
    {G : Set Ω} (hG : MeasurableSet[𝓕 s] G) :
    ∫ ω in G, stopIndicator τ (subIntegral A g W) s ω ∂P
      = ∫ ω in G, stopIndicator τ (subIntegral A g W) t ω ∂P := by
  have hG' : MeasurableSet G := 𝓕.le s G hG
  -- `S` is the part of `(s, t] × G` before `τ`
  set S : Set (ι × Ω) := Ioc s t ×ˢ G ∩ {p | (p.1 : WithTop ι) ≤ τ p.2} with hS
  have hS_meas : MeasurableSet[𝓕.predictable] S :=
    (measurableSet_predictable_Ioc_prod s t hG).inter hτ.measurableSet_predictable_ge
  have hSJ : S ⊆ Ioc ⊥ t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2} :=
    inter_subset_inter_left _ (prod_mono (Ioc_subset_Ioc_left bot_le) (subset_univ _))
  have hgS : IntegrableOn (fun p : ι × Ω ↦ g p.1 p.2) S (P.doleansMeasureOfMono W) :=
    .of_bound (hfin t S hS_meas hSJ).2.lt_top
      (hg.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ hg_le p.1 p.2)
  rw [eq_comm, ← sub_eq_zero, ← integral_sub (hint t).integrableOn (hint s).integrableOn,
    ← integral_indicator hG']
  refine integral_eq_zero_of_eq_stieltjesMeasureIic_sub hW_meas hWA hg hS_meas hgS
    (hgA t S hS_meas (fun p hp ↦ (hSJ hp).1.1) fun p hp ↦ (hSJ hp).2)
    (((hint t).sub (hint s)).indicator hG') fun ω ↦ ?_
  -- over `G`, the section of `S` is that of `(s, t] ∩ [[⊥, τ]]`, and it is empty elsewhere
  by_cases hω : ω ∈ G
  · have hsec : (fun u ↦ (u, ω)) ⁻¹' S
        = (fun u ↦ (u, ω)) ⁻¹' (Ioc s t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2}) := by
      ext u
      simp [hS, hω]
    simp only [indicator_of_mem hω, hsec]
    exact stopIndicator_subIntegral_sub (hA_var.locallyBoundedVariationOn ω)
      (hA_var.isRightContinuous ω) (integrableOn_Ioc_of_norm_le hg hg_le W ω) hst
  · have hsec : (fun u ↦ (u, ω)) ⁻¹' S = ∅ := by
      ext u
      simp [hS, hω]
    simp [indicator_of_notMem hω, hsec]

/-- The stopped process `A - A ⊥ - ∫ g dW` is a martingale with càdlàg paths, if the variation of
`A` up to `τ` has finite expectation and `g` is a density of `dA` with respect to `dV` before
`τ`. -/
private lemma martingale_stopIndicator_subIntegral [SigmaFinite P]
    [SigmaFiniteFiltration P 𝓕] (hA_var : HasFiniteVariation A) (hA : StronglyAdapted 𝓕 A)
    {W : ι → Ω → ℝ} (hW : Adapted 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hWA : (P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥)).trim 𝓕.predictable_le_prod)
    {g : ι → Ω → F} (hg : IsStronglyPredictable 𝓕 g) (hg_le : ∀ t ω, ‖g t ω‖ ≤ 1)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hτA : ∫⁻ ω, eVariationOn (stopIndicator τ A · ω) univ ∂P ≠ ∞)
    (hgA : ∀ (t : ι) (S : Set (ι × Ω)), MeasurableSet[𝓕.predictable] S → (∀ p ∈ S, p.1 ∈ Ioc ⊥ t) →
      (∀ p ∈ S, (p.1 : WithTop ι) ≤ τ p.2) →
      ∫ p in S, g p.1 p.2 ∂P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥)
        = ∫ ω, stieltjesMeasureIic (A · ω) t ((fun u ↦ (u, ω)) ⁻¹' S) ∂P) :
    Martingale (stopIndicator τ (subIntegral A g W)) 𝓕 P ∧
      ∀ ω, IsCadlag (stopIndicator τ (subIntegral A g W) · ω) := by
  have hW_meas : Measurable fun ω ↦ stieltjesMeasureOfMono (W · ω) :=
    TauCeti.measurable_stieltjesMeasureOfMono (fun t ↦ (hW t).mono (𝓕.le t) le_rfl) hW_mono hW_rc
  have hcadlag (ω : Ω) : IsCadlag (subIntegral A g W · ω) :=
    ((hA_var.isCadlag ω).sub .const).sub
      (isCadlag_integral_Ioc (integrableOn_Ioc_of_norm_le hg hg_le W ω))
  have hadapted : StronglyAdapted 𝓕 (subIntegral A g W) := fun t ↦
    ((hA t).sub ((hA ⊥).mono (𝓕.mono bot_le))).sub
      ((hg.isStronglyProgressive.setIntegral_stieltjesMeasureOfMono hW hW_mono hW_rc ⊥
        ).stronglyAdapted t)
  have hN_adapted : StronglyAdapted 𝓕 (stopIndicator τ (subIntegral A g W)) :=
    hadapted.stopIndicator (fun ω ↦ (hcadlag ω).isRightContinuous) hτ
  -- predictable sets of times before `τ` and `t` have finite Doléans measure
  have hfin (t : ι) (C : Set (ι × Ω)) (hC : MeasurableSet[𝓕.predictable] C)
      (hCJ : C ⊆ Ioc ⊥ t ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ p.2}) :
      P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) C ≠ ∞ ∧
        P.doleansMeasureOfMono W C ≠ ∞ := by
    have h : P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) C ≠ ∞ :=
      ne_top_of_le_ne_top hτA <|
        hA_var.doleansMeasureOfMono_variationProcess_le_lintegral_eVariationOn
          (fun r ↦ (hA r).mono (𝓕.le r)) (𝓕.predictable_le_prod C hC)
          (fun p hp ↦ (hCJ hp).1.1.2) fun p hp ↦ (hCJ hp).2
    refine ⟨h, ?_⟩
    rwa [← trim_measurableSet_eq 𝓕.predictable_le_prod hC, hWA,
      trim_measurableSet_eq 𝓕.predictable_le_prod hC]
  have hint (t : ι) : Integrable (stopIndicator τ (subIntegral A g W) t) P :=
    integrable_stopIndicator_subIntegral hA_var hA hW_meas hg hg_le hτ hfin
      ((hN_adapted t).mono (𝓕.le t)).aestronglyMeasurable
  refine ⟨⟨hN_adapted, @fun s t hst ↦ ?_⟩, fun ω ↦ ?_⟩
  · exact (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t)
      (fun _ _ _ ↦ (hint s).integrableOn) (fun G hG _ ↦
        setIntegral_stopIndicator_subIntegral_eq hA_var hW_meas hWA hg hg_le hτ hfin hgA hint
          hst hG) (hN_adapted s).aestronglyMeasurable).symm
  · rcases stopIndicator_path_cases τ (subIntegral A g W) ω with ⟨-, h⟩ | ⟨-, h⟩ | ⟨a, -, h⟩ <;>
      rw [h]
    · exact .const
    · exact hcadlag ω
    · exact (hcadlag ω).comp_min_const a

/-- **Predictable density with respect to an increasing process.** Let `A` be a strongly adapted
process of finite and locally integrable variation, with values in a Banach space. Let `W` be an
adapted process with nondecreasing right-continuous paths, whose Doléans measure agrees on
predictable sets with that of the variation process of `A`. Assume that the value space has the
Radon–Nikodým property with respect to this measure on the predictable σ-algebra, as a space with
the Radon–Nikodým property does (`TauCeti.HasRNP.hasRNPWith`). Then there is a predictable process
`g` with `‖g‖ ≤ 1` such that `A - ∫ g dW` is a local martingale, where the integral is over
`(⊥, t]`. The initial value `A ⊥` need not be integrable.

For finite `P`, the hypothesis on the Doléans measures holds if `W` is a compensator of the
variation process of `A`
(`ProbabilityTheory.IsPredictableCompensator.trim_doleansMeasureOfMono_eq`). -/
theorem HasLocallyIntegrableVariation.exists_isLocalMartingale_sub_setIntegral
    [SigmaFiniteFiltration P 𝓕] (hA_loc : HasLocallyIntegrableVariation A 𝓕 P)
    (hA_var : HasFiniteVariation A) (hA : StronglyAdapted 𝓕 A) {W : ι → Ω → ℝ} (hW : Adapted 𝓕 W)
    (hW_mono : ∀ ω, Monotone (W · ω)) (hW_rc : ∀ ω, IsRightContinuous (W · ω))
    (hWA : (P.doleansMeasureOfMono W).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥)).trim 𝓕.predictable_le_prod)
    (hF : @HasRNPWith (ι × Ω) 𝓕.predictable F _ _
      ((P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥)).trim 𝓕.predictable_le_prod)) :
    ∃ g : ι → Ω → F, IsStronglyPredictable 𝓕 g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      IsLocalMartingale (A - fun t ω ↦ ∫ u in Ioc ⊥ t, g u ω ∂stieltjesMeasureOfMono (W · ω))
        𝓕 P := by
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA' (t : ι) : StronglyMeasurable (A t) := (hA t).mono (𝓕.le t)
  -- localize: `R n` is the part of `(⊥, T i]` before `τ k`, where `(i, k)` is the pair `n`
  obtain ⟨τ, hτ, hAτ⟩ := hasLocallyIntegrableVariation_iff.1 hA_loc
  obtain ⟨T, hT⟩ := exists_seq_tendsto (atTop : Filter ι)
  set R : ℕ → Set (ι × Ω) := fun n ↦
    Ioc ⊥ (T n.unpair.1) ×ˢ univ ∩ {p | (p.1 : WithTop ι) ≤ τ n.unpair.2 p.2} with hR
  have hR_meas (n : ℕ) : MeasurableSet[𝓕.predictable] (R n) :=
    (measurableSet_predictable_Ioc_prod _ _ .univ).inter
      (hτ.isStoppingTime _).measurableSet_predictable_ge
  have hR_fin (n : ℕ) : P.doleansMeasureOfMono (TauCeti.variationProcess A ⊥) (R n) ≠ ∞ :=
    ne_top_of_le_ne_top (hAτ n.unpair.2).lintegral_eVariationOn_lt_top.ne <|
      hA_var.doleansMeasureOfMono_variationProcess_le_lintegral_eVariationOn hA'
        (𝓕.predictable_le_prod _ (hR_meas n)) (fun p hp ↦ hp.1.1.2) fun p hp ↦ hp.2
  obtain ⟨g, hg, hg_le, hgρ⟩ := hA_var.exists_isStronglyPredictable_density hA' hF hR_meas
    (T := fun n ↦ T n.unpair.1)
    (fun n ↦ inter_subset_left.trans (prod_mono Ioc_subset_Iic_self subset_rfl)) hR_fin
  refine ⟨g, hg, hg_le, ?_⟩
  -- it suffices that `A - A ⊥ - ∫ g dW` is a local martingale
  have hM_eq : (A - fun t ω ↦ ∫ u in Ioc ⊥ t, g u ω ∂stieltjesMeasureOfMono (W · ω))
      = subIntegral A g W + fun _ ↦ A ⊥ := by
    ext t ω
    simp only [Pi.sub_apply, Pi.add_apply, subIntegral]
    abel
  rw [hM_eq]
  refine IsLocalMartingale.add ?_ (isLocalMartingale_const_of_stronglyMeasurable (hA ⊥))
  refine isLocalMartingale_iff.2 (locally_iff_stopIndicator.2 ⟨τ, hτ, fun k ↦ ?_⟩)
  refine martingale_stopIndicator_subIntegral hA_var hA hW hW_mono hW_rc hWA hg hg_le
    (hτ.isStoppingTime k) (hAτ k).lintegral_eVariationOn_lt_top.ne fun t S hS hSt hSτ ↦ ?_
  -- `S` is contained in `R n` for a pair `n` with `t ≤ T n.unpair.1`
  obtain ⟨i, hi⟩ := (hT.eventually_ge_atTop t).exists
  have hSR : S ⊆ R (Nat.pair i k) := fun p hp ↦ by
    simp only [hR, Nat.unpair_pair]
    exact ⟨⟨⟨(hSt p hp).1, (hSt p hp).2.trans hi⟩, mem_univ _⟩, hSτ p hp⟩
  rw [hgρ _ S hS hSR]
  simp only [Nat.unpair_pair]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact (hA_var.locallyBoundedVariationOn ω).stieltjesMeasureIic_eq_of_subset
    (hA_var.isRightContinuous ω)
    (fun u hu ↦ (hSt _ hu).2.trans hi) fun u hu ↦ (hSt _ hu).2

end TauCeti
