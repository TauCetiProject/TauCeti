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

For `1 ≤ p`, the Lᵖ seminorm of the pointwise sum `∑ᵢ ‖fᵢ‖` of the norms of finitely many
functions is at most the sum of their Lᵖ seminorms (`TauCeti.eLpNorm_sum_norm_le`). A function
which is almost everywhere a finite sum of functions in Lᵖ with real norm bounds is in Lᵖ, with the
summed bound (`TauCeti.memLp_and_toReal_eLpNorm_le_of_ae_eq_sum`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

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

/-- If `f` is almost everywhere a finite sum `∑ i, g i` of functions in `Lᵖ`, `1 ≤ p`, with
`‖g i‖_p ≤ b i * e`, then `f` is in `Lᵖ` with `‖f‖_p ≤ (∑ i, b i) * e`. -/
theorem memLp_and_toReal_eLpNorm_le_of_ae_eq_sum {β : Type*} [Fintype β] {f : α → E}
    {g : β → α → E} (hfg : f =ᵐ[μ] ∑ i, g i) {b : β → ℝ} {e : ℝ}
    (hg : ∀ i, MemLp (g i) p μ ∧ (eLpNorm (g i) p μ).toReal ≤ b i * e) :
    MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤ (∑ i, b i) * e := by
  refine ⟨(memLp_finsetSum' _ fun i _ ↦ (hg i).1).ae_eq hfg.symm, ?_⟩
  rw [eLpNorm_congr_ae hfg]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ (hg i).1.eLpNorm_ne_top)
    (eLpNorm_sum_le Fact.out)).trans ?_
  rw [ENNReal.toReal_sum fun i _ ↦ (hg i).1.eLpNorm_ne_top, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ (hg i).2

end TauCeti
