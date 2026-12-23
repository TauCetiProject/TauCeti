/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Finite families of Bochner functions

Taking a finite weighted Lᵖ norm and taking the Lᵖ norm of the Bochner variable commute.
The measure on the Bochner variable is arbitrary: the finite sum version of Tonelli needs
no σ-finiteness assumption. Consequently an almost everywhere comparison between the finite
section norms gives the same comparison between the norms of the Lᵖ classes.

This is useful for lifting finite vector-valued operator inequalities to Bochner spaces at
the matching exponent.

For `1 ≤ p`, the Lᵖ seminorm of the pointwise sum `∑ᵢ ‖fᵢ‖` of the norms of finitely many
functions is at most the sum of their Lᵖ seminorms (`TauCeti.eLpNorm_sum_norm_le`). A function
which is almost everywhere a finite sum of functions in Lᵖ with real norm bounds is in Lᵖ, with the
summed bound (`TauCeti.memLp_and_toReal_eLpNorm_le_of_ae_eq_sum`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {ρ : Measure ι}
  {p : ℝ≥0∞}

/-- The finite weighted section norm of a.e. strongly measurable functions is a.e. measurable,
even when the outer measure is not σ-finite. -/
theorem aemeasurable_eLpNorm_finite {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (f : ι → α → ε) (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    AEMeasurable (fun t ↦ eLpNorm (fun i ↦ f i t) p ρ) μ := by
  let := Fintype.ofFinite ι
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    AEStronglyMeasurable.of_discrete, lintegral_fintype]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦
    ((hf i).eNorm.pow_const _).mul_const _).pow_const _

/-- Finite weighted `Lᵖ` section seminorms commute with the outer `Lᵖ` seminorm in powered
integral form. Neither measure is required to be σ-finite. -/
theorem lintegral_eLpNorm_finite_rpow {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (f : ι → α → ε) (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ∫⁻ t, eLpNorm (fun i ↦ f i t) p ρ ^ p.toReal ∂μ =
      ∫⁻ i, eLpNorm (f i) p μ ^ p.toReal ∂ρ := by
  let := Fintype.ofFinite ι
  simp_rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
    AEStronglyMeasurable.of_discrete, lintegral_fintype]
  rw [lintegral_finsetSum' _ (fun i _ ↦ ((hf i).eNorm.pow_const _).mul_const _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_mul_const'' _ ((hf i).eNorm.pow_const _),
    lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (hf i)]

variable {κ E F : Type*}
  [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : Measure κ}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Fact (1 ≤ p)]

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
  have hf := lintegral_eLpNorm_finite_rpow (fun i t ↦ f i t)
    (fun i ↦ Lp.aestronglyMeasurable (f i)) hp0 hp (ρ := ρ)
  have hg := lintegral_eLpNorm_finite_rpow (fun i t ↦ g i t)
    (fun i ↦ Lp.aestronglyMeasurable (g i)) hp0 hp (ρ := σ)
  simp only [← Lp.eNorm_def,
    lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp AEStronglyMeasurable.of_discrete] at hf hg
  rw [← hf, ← hg,
    ← lintegral_const_mul'' _ ((aemeasurable_eLpNorm_finite (fun i t ↦ g i t)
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

/-- If `f` is almost everywhere a finite sum `∑ i ∈ s, g i` of functions in `Lᵖ`, `1 ≤ p`, with
`‖g i‖_p ≤ b i`, then `f` is in `Lᵖ` with `‖f‖_p ≤ ∑ i ∈ s, b i`. -/
theorem memLp_and_toReal_eLpNorm_le_of_ae_eq_sum {β : Type*} {s : Finset β} {f : α → E}
    {g : β → α → E} (hfg : f =ᵐ[μ] ∑ i ∈ s, g i) (hg : ∀ i ∈ s, MemLp (g i) p μ) {b : β → ℝ}
    (hb : ∀ i ∈ s, (eLpNorm (g i) p μ).toReal ≤ b i) :
    MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤ ∑ i ∈ s, b i := by
  refine ⟨(memLp_finsetSum' s hg).ae_eq hfg.symm, ?_⟩
  simp only [toReal_eLpNorm] at hb
  rw [eLpNorm_congr_ae hfg, toReal_eLpNorm]
  exact (lpNorm_sum_le hg Fact.out).trans (Finset.sum_le_sum hb)

end TauCeti
