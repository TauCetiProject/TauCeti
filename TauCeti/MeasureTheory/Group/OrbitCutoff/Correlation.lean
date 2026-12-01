/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Summing correlations of an orbit cutoff

The sum of the integrals of a fixed function with two cutoff factors, one of them
translated, is its integral with a single cutoff. Decompose the cutoff measure as a sum
of measures before taking signed or complex integrals.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace MeasureTheory.IsOrbitCutoff

/-- The measure weighted by a counting cutoff is the sum of its densities against all
translates of that cutoff. Inverting the indexing group elements does not change the sum. -/
theorem sum_withDensity_mul_inv_smul {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace X] [MulAction Γ X]
    [MeasurableConstSMul Γ X] {β : X → ℝ≥0∞}
    (hβ : IsOrbitCutoff (count : Measure Γ) β) (μ : Measure X) :
    Measure.sum (fun g : Γ ↦ μ.withDensity (fun x ↦ β x * β (g⁻¹ • x))) =
      μ.withDensity β := by
  have hm (g : Γ) : Measurable (fun x ↦ β (g⁻¹ • x)) :=
    hβ.measurable.comp (measurable_const_smul _)
  have hsum : (∑' g : Γ, fun x ↦ β (g⁻¹ • x)) = 1 := by
    funext x
    rw [ENNReal.tsum_apply]
    exact ((Equiv.inv Γ).tsum_eq (fun g : Γ ↦ β (g • x))).trans
      ((isOrbitCutoff_count_iff.mp hβ).2 x)
  have hmul (g : Γ) : μ.withDensity (fun x ↦ β x * β (g⁻¹ • x)) =
      (μ.withDensity β).withDensity (fun x ↦ β (g⁻¹ • x)) :=
    withDensity_mul μ hβ.measurable (hm g)
  simp_rw [hmul, ← withDensity_tsum hm, hsum, withDensity_one]

/-- If `f` is integrable against the counting cutoff, summing its integrals against the
cutoff times each inverse translate recovers the single-cutoff integral. -/
theorem hasSum_integral_mul_inv_smul {Γ X E : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace X] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff (count : Measure Γ) β) {μ : Measure X} {f : X → E}
    (hf : Integrable f (μ.withDensity β)) :
    HasSum (fun g : Γ ↦ ∫ x, (β x * β (g⁻¹ • x)).toReal • f x ∂μ)
      (∫ x, f x ∂μ.withDensity β) := by
  have hf' : Integrable f (Measure.sum fun g : Γ ↦
      μ.withDensity fun x ↦ β x * β (g⁻¹ • x)) :=
    (hβ.sum_withDensity_mul_inv_smul μ).symm ▸ hf
  have hβ₁ (x : X) : β x ≤ 1 := by
    rw [← (isOrbitCutoff_count_iff.mp hβ).2 x]
    simpa using le_tsum (fun g : Γ ↦ β (g • x)) 1
  have heq (g : Γ) : (∫ x, f x ∂μ.withDensity (fun x ↦ β x * β (g⁻¹ • x))) =
      ∫ x, (β x * β (g⁻¹ • x)).toReal • f x ∂μ :=
    integral_withDensity_eq_integral_toReal_smul
      (hβ.measurable.mul (hβ.measurable.comp (measurable_const_smul (g⁻¹))))
      (ae_of_all μ fun x ↦ (mul_le_mul' (hβ₁ x) (hβ₁ (g⁻¹ • x))).trans_lt
        (by simp : (1 : ℝ≥0∞) * 1 < ∞)) f
  simpa only [heq, hβ.sum_withDensity_mul_inv_smul μ] using hasSum_integral_measure hf'

end MeasureTheory.IsOrbitCutoff
