/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.AddChar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier coefficients of absolutely convergent character series

Integration against the inverse of a circle-valued character selects precisely the terms
with that character. Several terms with the same frequency contribute to the same coefficient,
including when the coefficients are themselves integrals over another measure space.
-/

public section

open MeasureTheory

namespace AddChar

variable {G E ι : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  {μ : Measure G} [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A Fourier coefficient of an absolutely summable character series with values in a complex
Banach space is the sum of the coefficients with the tested character `ψ`. -/
theorem integral_inv_smul_tsum_coe_circle_smul [CompleteSpace E]
    (ψ : AddChar G Circle) (χ : ι → AddChar G Circle) (c : ι → E)
    (hχ : ∀ i, AEStronglyMeasurable (fun x ↦ ((χ i - ψ : AddChar G Circle) x : ℂ)) μ)
    (hc : Summable fun i ↦ ‖c i‖) :
    ∫ x, (ψ x : ℂ)⁻¹ • (∑' i, (χ i x : ℂ) • c i) ∂μ =
      ∑' i : ↑({i | χ i = ψ} : Set ι), c i := by
  have hsum (x : G) : (ψ x : ℂ)⁻¹ • (∑' i, (χ i x : ℂ) • c i) =
      ∑' i, ((χ i - ψ : AddChar G Circle) x : ℂ) • c i := by
    rw [← tsum_const_smul'']
    apply tsum_congr
    intro i
    simp only [smul_smul, sub_apply, map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv]
    rw [mul_comm]
  simp_rw [hsum]
  exact (tsum_eq_integral_tsum_smul μ hχ hc (S := {i | χ i = ψ}) (fun _ ↦ sub_eq_zero)).symm

/-- Fourier extraction for a countable series whose terms are absolutely integrable in total
norm over a second measure space. Only the character factor depends on the outer variable. -/
theorem integral_inv_smul_integral_tsum_coe_circle_smul {X : Type*}
    [Countable ι] [MeasurableSpace X] {ν : Measure X}
    (ψ : AddChar G Circle) (χ : ι → AddChar G Circle) (k : ι → X → E)
    (hχ : ∀ i, AEStronglyMeasurable (fun x ↦ ((χ i - ψ : AddChar G Circle) x : ℂ)) μ)
    (hk : ∀ i, Integrable (k i) ν) (hs : Summable fun i ↦ ∫ x, ‖k i x‖ ∂ν) :
    ∫ y, (ψ y : ℂ)⁻¹ • (∫ x, ∑' i, (χ i y : ℂ) • k i x ∂ν) ∂μ =
      ∑' i : ↑({i | χ i = ψ} : Set ι), ∫ x, k i x ∂ν := by
  by_cases hE : CompleteSpace E
  · have hintegral (y : G) : (∫ x, ∑' i, (χ i y : ℂ) • k i x ∂ν) =
        ∑' i, (χ i y : ℂ) • ∫ x, k i x ∂ν := by
      calc
        _ = ∑' i, ∫ x, (χ i y : ℂ) • k i x ∂ν :=
          (integral_tsum_of_summable_integral_norm (F := fun i x ↦ (χ i y : ℂ) • k i x)
            (fun i ↦ (hk i).smul (χ i y : ℂ)) (by simpa [norm_smul] using hs)).symm
        _ = _ := by simp only [integral_smul]
    simp_rw [hintegral]
    exact ψ.integral_inv_smul_tsum_coe_circle_smul χ _ hχ
      (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _))
  · simp [integral_of_not_completeSpace hE]

end AddChar
