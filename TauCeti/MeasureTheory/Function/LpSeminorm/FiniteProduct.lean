/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Hölder's inequality for finite products

The product inequality for extended `Lᵖ` seminorms follows by iterating the binary inequality.
At a positive resulting exponent the inequality needs no measurability assumptions. At
exponent zero the product must be almost everywhere strongly measurable when the right-hand
side is finite.

For a finite-sum equal-exponent special case see [Axiom Math's `AreaLaw2D`](https://github.com/AxiomMath/AreaLaw2D/blob/7768136b2e90d736e5de25a6d857b2ea4fdea7b2/AreaLawForMathlib/Analysis/MeanInequalitiesFinProd.lean#L5-L21)
(statement reference).
-/

public section

open Finset
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedCommRing 𝕜] [NormOneClass 𝕜]

/-- Hölder's inequality for a finite product with positive resulting exponent. -/
theorem eLpNorm_finset_prod_le_of_pos (μ : Measure Ω) (f : ι → Ω → 𝕜)
    (p : ι → ℝ≥0∞) {s : Finset ι}
    (hr : 0 < (∑ i ∈ s, (p i)⁻¹)⁻¹) :
    eLpNorm (∏ i ∈ s, f i) (∑ i ∈ s, (p i)⁻¹)⁻¹ μ ≤ ∏ i ∈ s, eLpNorm (f i) (p i) μ := by
  induction s using cons_induction with
  | empty =>
    simp only [prod_empty, sum_empty, ENNReal.inv_zero, Pi.one_def]
    by_cases hμ : μ = 0
    · simp [hμ]
    · rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ hμ, eNorm_one]
  | cons i s hi ih =>
    rw [prod_cons, prod_cons, sum_cons]
    let r : ℝ≥0∞ := ((p i)⁻¹ + ∑ j ∈ s, (p j)⁻¹)⁻¹
    rw [sum_cons] at hr
    -- Use the same name for the output exponent in the positivity hypothesis and the goal,
    -- so both match the exponent in the binary Hölder step.
    change 0 < r at hr
    change eLpNorm (f i * ∏ j ∈ s, f j) r μ ≤ eLpNorm (f i) (p i) μ * _
    have htail : 0 < (∑ j ∈ s, (p j)⁻¹)⁻¹ := by
      by_contra! h
      have htop : (∑ j ∈ s, (p j)⁻¹) = ∞ := ENNReal.inv_eq_zero.mp (le_antisymm h bot_le)
      simp [r, htop] at hr
    let : ENNReal.HolderTriple (p i) (∑ j ∈ s, (p j)⁻¹)⁻¹ r := ⟨by simp [r]⟩
    have hmul :
        eLpNorm (f i * ∏ j ∈ s, f j) r μ ≤
          eLpNorm (f i) (p i) μ * eLpNorm (∏ j ∈ s, f j) (∑ j ∈ s, (p j)⁻¹)⁻¹ μ := by
      simpa only [ENNReal.coe_one, one_mul, Pi.mul_def] using
        (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) 1 continuous_mul
          (ae_of_all _ fun x ↦ by
            simpa only [NNReal.coe_one, one_mul] using norm_mul_le (f i x) ((∏ j ∈ s, f j) x))
          hr (f := f i) (g := ∏ j ∈ s, f j))
    exact hmul.trans (mul_le_mul_right (ih htail) _)

/-- Hölder's inequality for arbitrary finite products of functions. Measurability
of the product is needed only at resulting exponent zero when the bound is finite. -/
theorem eLpNorm_finset_prod_le (μ : Measure Ω) (f : ι → Ω → 𝕜)
    (p : ι → ℝ≥0∞) (s : Finset ι)
    (hzero : (∑ i ∈ s, (p i)⁻¹)⁻¹ = 0 → (∏ i ∈ s, eLpNorm (f i) (p i) μ) ≠ ∞ →
      AEStronglyMeasurable (∏ i ∈ s, f i) μ) :
    eLpNorm (∏ i ∈ s, f i) (∑ i ∈ s, (p i)⁻¹)⁻¹ μ ≤ ∏ i ∈ s, eLpNorm (f i) (p i) μ := by
  by_cases hr : (∑ i ∈ s, (p i)⁻¹)⁻¹ = 0
  · by_cases htop : (∏ i ∈ s, eLpNorm (f i) (p i) μ) = ∞
    · rw [htop]
      exact le_top
    · rw [hr, eLpNorm_exponent_zero (hzero hr htop)]
      exact zero_le
  · exact eLpNorm_finset_prod_le_of_pos μ f p (pos_iff_ne_zero.mpr hr)

/-- Generalized Hölder's inequality for a finite family of almost everywhere
strongly measurable functions, with the exponent given by its reciprocal. -/
theorem eLpNorm_prod_le (μ : Measure Ω) (f : ι → Ω → 𝕜) (p : ι → ℝ≥0∞)
    (s : Finset ι) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) {r : ℝ≥0∞}
    (hr : (∑ i ∈ s, (p i)⁻¹) = r⁻¹) :
    eLpNorm (∏ i ∈ s, f i) r μ ≤ ∏ i ∈ s, eLpNorm (f i) (p i) μ := by
  simpa only [hr, inv_inv] using
    eLpNorm_finset_prod_le μ f p s (fun _ _ ↦ s.aestronglyMeasurable_prod hf)

end MeasureTheory
