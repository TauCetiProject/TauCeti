/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Countable families of Bochner functions

Taking a countable weighted Lᵖ norm and taking the Lᵖ norm of the Bochner variable commute.
The measure on the Bochner variable is arbitrary: the countable sum version of Tonelli needs
no σ-finiteness assumption. Consequently an almost everywhere comparison between the countable
section norms gives the same comparison between the norms of the Lᵖ classes.

For a probability on the countable index set, the iterated norm is bounded by the supremum of
the coordinate norms (`MeasureTheory.Measure.eLpNorm_eLpNorm_le_iSup`), for every exponent. At
the exponent `∞` this and the measurability of the section norms use that the `L^∞` seminorm on a
countable index type is the supremum over the indices of positive mass
(`MeasureTheory.eLpNorm_top_eq_iSup_measure_singleton_ne_zero`). Applied to indicators, the bound
controls the norm of the root of the membership probability of a countable null-measurable set
family (`MeasureTheory.Measure.eLpNorm_measure_setOf_mem_rpow_le_iSup`).

This is useful for lifting finite vector-valued operator inequalities to Bochner spaces at
the matching exponent.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- On a countable index type, the `L^∞` seminorm of a family is the supremum of its extended norms
at the indices of positive mass. -/
theorem eLpNorm_top_eq_iSup_measure_singleton_ne_zero {ι ε : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [TopologicalSpace ε] [ContinuousENorm ε]
    {ρ : Measure ι} (g : ι → ε) :
    eLpNorm g ∞ ρ = ⨆ (i) (_ : ρ {i} ≠ 0), ‖g i‖ₑ := by
  rw [eLpNorm_exponent_top .of_discrete, eLpNormEssSup]
  exact le_antisymm (essSup_le_of_ae_le _ (ae_iff_of_countable.2 fun i hi ↦ le_iSup₂_of_le i hi
    le_rfl)) (iSup₂_le fun i hi ↦
      ae_iff_of_countable.1 (ENNReal.ae_le_essSup (fun i ↦ ‖g i‖ₑ)) i hi)

end MeasureTheory

namespace TauCeti

variable {α ι κ E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {ρ : Measure ι}
  [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : Measure κ}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedAddCommGroup E] [Fact (1 ≤ p)] in
/-- The countable weighted section norm of a.e. strongly measurable functions is a.e. measurable,
for every exponent, even when the spatial measure is not σ-finite. The target need only have
continuous extended norm. -/
theorem aemeasurable_eLpNorm_countable [TopologicalSpace E] [ContinuousENorm E]
    {f : ι → α → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEMeasurable (fun t ↦ eLpNorm (fun i ↦ f i t) p ρ) μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hzero (t : α) : eLpNorm (fun i ↦ f i t) 0 ρ = 0 := eLpNorm_exponent_zero .of_discrete
    simp only [hzero, aemeasurable_const]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp_rw [eLpNorm_top_eq_iSup_measure_singleton_ne_zero]
    exact AEMeasurable.iSup fun i ↦ AEMeasurable.iSup fun _ ↦ (hf i).eNorm
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (AEStronglyMeasurable.of_discrete), lintegral_countable']
  exact (AEMeasurable.tsum fun i ↦
    ((hf i).eNorm.pow_const _).mul_const _).pow_const _

omit [NormedAddCommGroup E] [Fact (1 ≤ p)] in
/-- Countable weighted Lᵖ norms commute with the spatial Lᵖ seminorm, in powered integral form.
Neither measure is required to be σ-finite, and the functions need only be a.e. strongly
measurable with continuous extended norm. -/
theorem lintegral_eLpNorm_countable_rpow [TopologicalSpace E] [ContinuousENorm E]
    {f : ι → α → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ∫⁻ t, eLpNorm (fun i ↦ f i t) p ρ ^ p.toReal ∂μ =
      eLpNorm (fun i ↦ eLpNorm (f i) p μ) p ρ ^ p.toReal := by
  simp_rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
    (AEStronglyMeasurable.of_discrete), eNorm_eq_self, lintegral_countable']
  rw [lintegral_tsum (fun i ↦ ((hf i).eNorm.pow_const _).mul_const _)]
  apply tsum_congr
  intro i
  rw [lintegral_mul_const'' _ ((hf i).eNorm.pow_const _),
    lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (hf i)]

/-- An a.e. comparison between countable section norms gives the same comparison for the
Lᵖ-valued families, with no change in the constant. The two countable index sets and their
weights may differ. -/
theorem eLpNorm_le_mul_of_ae_section_le (f : ι → Lp E p μ) (g : κ → Lp F p μ)
    (hp : p ≠ ∞) {C : ℝ≥0∞}
    (h : ∀ᵐ t ∂μ, eLpNorm (fun i ↦ f i t) p ρ ≤ C * eLpNorm (fun i ↦ g i t) p σ) :
    eLpNorm f p ρ ≤ C * eLpNorm g p σ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← ENNReal.rpow_le_rpow_iff (ENNReal.toReal_pos hp0 hp), ENNReal.mul_rpow_of_nonneg _ _
    (ENNReal.toReal_nonneg)]
  have hf := lintegral_eLpNorm_countable_rpow (fun i ↦ Lp.aestronglyMeasurable (f i)) hp0 hp
    (ρ := ρ)
  have hg := lintegral_eLpNorm_countable_rpow (fun i ↦ Lp.aestronglyMeasurable (g i)) hp0 hp
    (ρ := σ)
  simp only [← Lp.eNorm_def, eLpNorm_eNorm _ .of_discrete] at hf hg
  rw [← hf, ← hg,
    ← lintegral_const_mul'' _ ((aemeasurable_eLpNorm_countable
      (fun i ↦ Lp.aestronglyMeasurable (g i))).pow_const _)]
  exact lintegral_mono_ae (h.mono fun t ht ↦ by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg] using
      ENNReal.rpow_le_rpow ht ENNReal.toReal_nonneg)

end TauCeti

namespace MeasureTheory.Measure

/-- For a probability measure on a countable index type with measurable singletons, the `L^p` norm
in `w` of the `ℓ^p(ρ)` norms of `(fᵢ(w))ᵢ` is at most the supremum of the `L^p` norms of the `fᵢ`,
for every exponent, including zero and `∞`. No measurability is assumed: a coefficient that is not
a.e. strongly measurable has infinite `L^p` seminorm. -/
theorem eLpNorm_eLpNorm_le_iSup {ι Ω ε : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : Measure Ω} (ρ : Measure ι) [IsProbabilityMeasure ρ] {p : ℝ≥0∞} (f : ι → Ω → ε) :
    eLpNorm (fun w ↦ eLpNorm (fun i ↦ f i w) p ρ) p μ ≤
      ⨆ i, eLpNorm (f i) p μ := by
  by_cases hsup : ⨆ i, eLpNorm (f i) p μ = ∞
  · rw [hsup]
    exact le_top
  have hf (i : ι) : AEStronglyMeasurable (f i) μ := aestronglyMeasurable_of_eLpNorm_ne_top
    (ne_top_of_le_ne_top hsup (le_iSup (fun j ↦ eLpNorm (f j) p μ) i))
  by_cases hp0 : p = 0
  · subst p
    have hzero (w : Ω) : eLpNorm (fun i ↦ f i w) 0 ρ = 0 :=
      eLpNorm_exponent_zero .of_discrete
    simp only [hzero, eLpNorm_exponent_zero aestronglyMeasurable_const]
    exact bot_le
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_exponent_top (TauCeti.aemeasurable_eLpNorm_countable hf).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_all_iff.2 fun i ↦ ae_le_eLpNormEssSup (f := f i) (μ := μ)] with w hw
    rw [eNorm_eq_self, eLpNorm_top_eq_iSup_measure_singleton_ne_zero]
    exact iSup₂_le fun i _ ↦ le_iSup_of_le i ((hw i).trans_eq (eLpNorm_exponent_top (hf i)).symm)
  have hmeas := (TauCeti.aemeasurable_eLpNorm_countable hf (ρ := ρ) (p := p)).aestronglyMeasurable
  refine eLpNorm_le_of_lintegral_rpow_le hp0 hp hmeas ?_
  simp only [eNorm_eq_self]
  rw [TauCeti.lintegral_eLpNorm_countable_rpow hf hp0 hp,
    ← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp .of_discrete]
  exact lintegral_le_const (.of_forall fun i ↦ ENNReal.rpow_le_rpow
    (by simpa only [eNorm_eq_self] using le_iSup (fun j ↦ eLpNorm (f j) p μ) i)
    ENNReal.toReal_nonneg)

/-- The `L^r` norm of the `r`-th root of the probability of membership in a countable
null-measurable set family is bounded by the `r`-th root of the supremum of its spatial measures. -/
theorem eLpNorm_measure_setOf_mem_rpow_le_iSup {ι Ω : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : Measure ι) [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r)
    {s : ι → Set Ω} (hs : ∀ i, NullMeasurableSet (s i) μ) :
    eLpNorm (fun w ↦ ρ {i | w ∈ s i} ^ (1 / r)) (.ofReal r) μ ≤
      (⨆ i, μ (s i)) ^ (1 / r) := by
  classical
  have hr0 : ENNReal.ofReal r ≠ 0 := by positivity
  have hnorm (w : Ω) :
      eLpNorm (fun i ↦ (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) (.ofReal r) ρ =
        ρ {i | w ∈ s i} ^ (1 / r) := by
    have heq : (fun i ↦ (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) =
        {i | w ∈ s i}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext i
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [heq, eLpNorm_indicator_const (Set.to_countable _).measurableSet.nullMeasurableSet
      hr0 ENNReal.ofReal_ne_top]
    simp only [eNorm_eq_self, one_mul, ENNReal.toReal_ofReal hr.le]
  have hcoord (i : ι) : eLpNorm ((s i).indicator (fun _ ↦ (1 : ℝ≥0∞))) (.ofReal r) μ =
      μ (s i) ^ (1 / r) := by
    rw [eLpNorm_indicator_const (hs i) hr0 ENNReal.ofReal_ne_top]
    simp only [eNorm_eq_self, one_mul, ENNReal.toReal_ofReal hr.le]
  have h := eLpNorm_eLpNorm_le_iSup (μ := μ) (p := .ofReal r) ρ
    (fun i ↦ (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)))
  simpa only [hnorm, hcoord, ENNReal.iSup_rpow_of_pos (by positivity : 0 < 1 / r)] using h

end MeasureTheory.Measure
