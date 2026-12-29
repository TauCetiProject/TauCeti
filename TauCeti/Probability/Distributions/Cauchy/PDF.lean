/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Cauchy
/-!
# Density API for the Cauchy distribution

This file connects nondegenerate Cauchy laws to `HasPDF` and identifies `pdf` and the
Radon--Nikodym derivative at every scale, including the singular zero-scale boundary.
It also computes the largest value of the density.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace TauCeti.Probability
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
/-- The largest value of the Cauchy density with scale `γ` is `1 / (π γ)`, attained at the location.
At scale zero both sides are `0`. -/
theorem iSup_cauchyPDFReal (x₀ : ℝ) (γ : ℝ≥0) :
    ⨆ x, cauchyPDFReal x₀ γ x = (Real.pi * γ)⁻¹ := by
  have h : IsGreatest (Set.range (cauchyPDFReal x₀ γ)) (Real.pi * γ)⁻¹ := by
    refine ⟨⟨x₀, by simp [cauchyPDFReal_def', mul_comm]⟩, Set.forall_mem_range.2 fun x ↦ ?_⟩
    rw [cauchyPDFReal_def', mul_inv, NNReal.coe_inv]
    exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  exact h.isLUB.iSup_eq
/-- Lebesgue measure is absolutely continuous with respect to every nondegenerate Cauchy law. -/
theorem volume_absolutelyContinuous_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    volume ≪ cauchyMeasure x₀ γ := by
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ]
  exact withDensity_absolutelyContinuous' (measurable_cauchyPDF x₀ γ).aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.2 (cauchyPDF_pos x₀ hγ x)).ne')
/-- A variable with a nondegenerate Cauchy law has a density.

`γ ≠ 0` is required. The zero-scale law is `Measure.dirac x₀`, which is singular with respect to
`volume`. -/
theorem hasPDF_of_hasLaw_cauchyMeasure {x₀ : ℝ} {γ : ℝ≥0} (hγ : γ ≠ 0)
    (hX : HasLaw X (cauchyMeasure x₀ γ) P) : HasPDF X P :=
  HasLaw.hasPDF (by rwa [cauchyMeasure_of_scale_ne_zero _ hγ] at hX)
    (measurable_cauchyPDF x₀ γ).aemeasurable
/-- The Radon--Nikodym derivative of a Cauchy law is `cauchyPDF`, at **every** scale.

No nondegeneracy hypothesis is needed. At zero scale the law is `Measure.dirac x₀`, singular with
respect to `volume`, so the derivative vanishes almost everywhere, and `cauchyPDF x₀ 0` vanishes
too. -/
theorem rnDeriv_cauchyMeasure (x₀ : ℝ) (γ : ℝ≥0) :
    (cauchyMeasure x₀ γ).rnDeriv volume =ᵐ[volume] cauchyPDF x₀ γ := by
  by_cases hγ : γ = 0
  · subst hγ
    rw [cauchyMeasure_zero_scale, cauchyPDF_scale_zero]
    exact Measure.rnDeriv_eq_zero_of_mutuallySingular (mutuallySingular_dirac x₀ volume)
      Measure.AbsolutelyContinuous.rfl
  · rw [cauchyMeasure_of_scale_ne_zero _ hγ]
    exact Measure.rnDeriv_withDensity volume (measurable_cauchyPDF x₀ γ)
/-- **The singular boundary.** At zero scale the Cauchy law is `Measure.dirac x₀`, so its
Radon--Nikodym derivative with respect to `volume` vanishes almost everywhere. -/
theorem rnDeriv_cauchyMeasure_zero_scale (x₀ : ℝ) :
    (cauchyMeasure x₀ 0).rnDeriv volume =ᵐ[volume] 0 := by
  simp
/-- The density of a Cauchy law is `cauchyPDF`, at **every** scale. -/
theorem pdf_eq_cauchyPDF_of_hasLaw_cauchyMeasure {x₀ : ℝ} {γ : ℝ≥0}
    (hX : HasLaw X (cauchyMeasure x₀ γ) P) : pdf X P =ᵐ[volume] cauchyPDF x₀ γ := by
  rw [pdf_def, hX.map_eq]
  exact rnDeriv_cauchyMeasure x₀ γ
end TauCeti.Probability
