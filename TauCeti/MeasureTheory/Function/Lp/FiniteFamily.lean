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
# Finite families of Bochner functions

Taking a finite weighted Lᵖ norm and taking the Lᵖ norm of the Bochner variable commute.
The measure on the Bochner variable is arbitrary: the finite sum version of Tonelli needs
no σ-finiteness assumption. Consequently an almost everywhere comparison between the finite
section norms gives the same comparison between the norms of the Lᵖ classes.

For a probability on the finite index set, the iterated norm is bounded by the largest
coordinate norm (`MeasureTheory.Measure.eLpNorm_eLpNorm_le_iSup`). Applied to indicators, this
bounds the norm of the root of the membership probability of a finite measurable set family
(`MeasureTheory.Measure.eLpNorm_measure_setOf_mem_rpow_le_iSup`).

This is useful for lifting finite vector-valued operator inequalities to Bochner spaces at
the matching exponent.

For `1 ≤ p`, the Lᵖ seminorm of the pointwise sum `∑ᵢ ‖fᵢ‖` of the norms of finitely many
functions is at most the sum of their Lᵖ seminorms (`TauCeti.eLpNorm_sum_norm_le`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α ι κ E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {ρ : Measure ι}
  [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : Measure κ}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedAddCommGroup E] [Fact (1 ≤ p)] in
/-- The finite weighted section norm of a.e. strongly measurable functions is a.e. measurable,
even when the spatial measure is not σ-finite. The target need only have continuous extended
norm. -/
theorem aemeasurable_eLpNorm_finite [TopologicalSpace E] [ContinuousENorm E]
    {f : ι → α → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    AEMeasurable (fun t ↦ eLpNorm (fun i ↦ f i t) p ρ) μ := by
  let := Fintype.ofFinite ι
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (AEStronglyMeasurable.of_discrete), lintegral_fintype]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦
    ((hf i).eNorm.pow_const _).mul_const _).pow_const _

omit [NormedAddCommGroup E] [Fact (1 ≤ p)] in
/-- Finite weighted Lᵖ norms commute with the spatial Lᵖ seminorm, in powered integral form.
Neither measure is required to be σ-finite, and the functions need only be a.e. strongly
measurable with continuous extended norm. -/
theorem lintegral_eLpNorm_finite_rpow [TopologicalSpace E] [ContinuousENorm E]
    {f : ι → α → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ∫⁻ t, eLpNorm (fun i ↦ f i t) p ρ ^ p.toReal ∂μ =
      eLpNorm (fun i ↦ eLpNorm (f i) p μ) p ρ ^ p.toReal := by
  let := Fintype.ofFinite ι
  simp_rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
    (AEStronglyMeasurable.of_discrete), eNorm_eq_self, lintegral_fintype]
  rw [lintegral_finsetSum']
  · apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_mul_const'' _ ((hf i).eNorm.pow_const _),
      lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (hf i)]
  · intro i _
    exact ((hf i).eNorm.pow_const _).mul_const _

/-- An a.e. comparison between finite section norms gives the same comparison for the
Lᵖ-valued families, with no change in the constant. The two finite index sets and their
weights may differ. -/
theorem eLpNorm_le_mul_of_ae_section_le (f : ι → Lp E p μ) (g : κ → Lp F p μ)
    (hp : p ≠ ∞) {C : ℝ≥0∞}
    (h : ∀ᵐ t ∂μ, eLpNorm (fun i ↦ f i t) p ρ ≤ C * eLpNorm (fun i ↦ g i t) p σ) :
    eLpNorm f p ρ ≤ C * eLpNorm g p σ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← ENNReal.rpow_le_rpow_iff (ENNReal.toReal_pos hp0 hp), ENNReal.mul_rpow_of_nonneg _ _
    (ENNReal.toReal_nonneg)]
  have hf := lintegral_eLpNorm_finite_rpow (fun i ↦ Lp.aestronglyMeasurable (f i)) hp0 hp
    (ρ := ρ)
  have hg := lintegral_eLpNorm_finite_rpow (fun i ↦ Lp.aestronglyMeasurable (g i)) hp0 hp
    (ρ := σ)
  simp only [← Lp.eNorm_def, eLpNorm_eNorm _ .of_discrete] at hf hg
  rw [← hf, ← hg,
    ← lintegral_const_mul'' _ ((aemeasurable_eLpNorm_finite
      (fun i ↦ Lp.aestronglyMeasurable (g i)) hp0 hp).pow_const _)]
  exact lintegral_mono_ae (h.mono fun t ht ↦ by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg] using
      ENNReal.rpow_le_rpow ht ENNReal.toReal_nonneg)

/-- **Triangle inequality for a finite sum of norms.** For `1 ≤ p`, the Lᵖ seminorm of
`x ↦ ∑ᵢ ‖fᵢ x‖` is at most `∑ᵢ ‖fᵢ‖_p`. -/
theorem eLpNorm_sum_norm_le {β : Type*} (s : Finset β) {f : β → α → E}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun x ↦ ∑ i ∈ s, ‖f i x‖) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  have hsum : (fun x ↦ ∑ i ∈ s, ‖f i x‖) = ∑ i ∈ s, fun x ↦ ‖f i x‖ := by
    funext x
    simp
  rw [hsum]
  exact (eLpNorm_sum_le Fact.out).trans_eq
    (Finset.sum_congr rfl fun i hi ↦ eLpNorm_norm (f i) (hf i hi))

end TauCeti

namespace MeasureTheory.Measure

/-- For a probability measure on a finite index type with measurable singletons, the `L^p` norm
in `w` of the `ℓ^p(ρ)` norms of `(fᵢ(w))ᵢ` is at most the largest `L^p` norm of the `fᵢ`,
for any finite exponent, including zero. -/
theorem eLpNorm_eLpNorm_le_iSup {ι Ω ε : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : Measure Ω} (ρ : Measure ι) [IsProbabilityMeasure ρ] {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ι → Ω → ε}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun w ↦ eLpNorm (fun i ↦ f i w) p ρ) p μ ≤
      ⨆ i, eLpNorm (f i) p μ := by
  by_cases hp0 : p = 0
  · subst p
    have hzero (w : Ω) : eLpNorm (fun i ↦ f i w) 0 ρ = 0 :=
      eLpNorm_exponent_zero .of_discrete
    simp only [hzero, eLpNorm_exponent_zero aestronglyMeasurable_const]
    exact bot_le
  have hmeas := (TauCeti.aemeasurable_eLpNorm_finite hf hp0 hp (ρ := ρ)).aestronglyMeasurable
  refine eLpNorm_le_of_lintegral_rpow_le hp0 hp hmeas ?_
  simp only [eNorm_eq_self]
  rw [TauCeti.lintegral_eLpNorm_finite_rpow hf hp0 hp,
    ← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp .of_discrete]
  exact lintegral_le_const (.of_forall fun i ↦ ENNReal.rpow_le_rpow
    (by simpa only [eNorm_eq_self] using le_iSup (fun j ↦ eLpNorm (f j) p μ) i)
    ENNReal.toReal_nonneg)

/-- The `L^r` norm of the `r`-th root of the probability of membership in a finite measurable
set family is bounded by the `r`-th root of its largest spatial measure. -/
theorem eLpNorm_measure_setOf_mem_rpow_le_iSup {ι Ω : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : Measure ι) [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r)
    {s : ι → Set Ω} (hs : ∀ i, MeasurableSet (s i)) :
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
    rw [heq, eLpNorm_indicator_const (Set.toFinite _).measurableSet.nullMeasurableSet
      hr0 ENNReal.ofReal_ne_top]
    simp only [eNorm_eq_self, one_mul, ENNReal.toReal_ofReal hr.le]
  have hcoord (i : ι) : eLpNorm ((s i).indicator (fun _ ↦ (1 : ℝ≥0∞))) (.ofReal r) μ =
      μ (s i) ^ (1 / r) := by
    rw [eLpNorm_indicator_const (hs i).nullMeasurableSet hr0 ENNReal.ofReal_ne_top]
    simp only [eNorm_eq_self, one_mul, ENNReal.toReal_ofReal hr.le]
  have h := eLpNorm_eLpNorm_le_iSup (μ := μ) (p := .ofReal r) ρ ENNReal.ofReal_ne_top
    (f := fun i ↦ (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (fun i ↦ (measurable_const.indicator (hs i)).aestronglyMeasurable)
  simpa only [hnorm, hcoord, ENNReal.iSup_rpow_of_pos (by positivity : 0 < 1 / r)] using h

end MeasureTheory.Measure
