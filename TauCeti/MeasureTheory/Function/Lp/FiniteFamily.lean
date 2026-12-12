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

This is useful for lifting finite vector-valued operator inequalities to Bochner spaces at
the matching exponent.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α ι κ E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {ρ : Measure ι}
  [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : Measure κ}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The finite weighted section norm of representatives of Lᵖ classes is a.e. measurable,
even when the measure of the Bochner variable is not σ-finite. -/
theorem aemeasurable_eLpNorm_finite (f : ι → Lp E p μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    AEMeasurable (fun t ↦ eLpNorm (fun i ↦ f i t) p ρ) μ := by
  let := Fintype.ofFinite ι
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (AEStronglyMeasurable.of_discrete), lintegral_fintype]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦
    ((Lp.aestronglyMeasurable (f i)).eNorm.pow_const _).mul_const _).pow_const _

/-- Finite weighted Lᵖ norms commute with the Bochner Lᵖ norm, in powered integral form.
Neither measure is required to be σ-finite. -/
theorem lintegral_eLpNorm_finite_rpow (f : ι → Lp E p μ) (hp : p ≠ ∞) :
    ∫⁻ t, eLpNorm (fun i ↦ f i t) p ρ ^ p.toReal ∂μ = eLpNorm f p ρ ^ p.toReal := by
  let := Fintype.ofFinite ι
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  simp_rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
    (AEStronglyMeasurable.of_discrete), lintegral_fintype]
  rw [lintegral_finsetSum']
  · apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_mul_const'' _ ((Lp.aestronglyMeasurable (f i)).eNorm.pow_const _),
      lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (Lp.aestronglyMeasurable (f i)),
      Lp.eNorm_def]
  · intro i _
    exact ((Lp.aestronglyMeasurable (f i)).eNorm.pow_const _).mul_const _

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
  rw [← lintegral_eLpNorm_finite_rpow f hp,
    ← lintegral_eLpNorm_finite_rpow g hp,
    ← lintegral_const_mul'' _ ((aemeasurable_eLpNorm_finite g hp0 hp).pow_const _)]
  exact lintegral_mono_ae (h.mono fun t ht ↦ by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg] using
      ENNReal.rpow_le_rpow ht ENNReal.toReal_nonneg)

end MeasureTheory.Lp
