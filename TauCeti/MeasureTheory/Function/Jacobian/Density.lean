/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Integrating densities after changing coordinates

On a finite-dimensional real vector space the same absolute Jacobian gives
both integrability and equality of integrals for any additive Haar measure.
The functions may take values in a real normed space. The derivative need only be specified
within the set of integration, including at its boundary points. The formulas follow from
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` and
`MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul`.
-/

public section

open MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E → E} {s : Set E} {f g : E → F}

namespace MeasureTheory.Measure

variable {A : E → E →L[ℝ] E}

/-- An injective change of variables with derivative `A` within `s` preserves the integral
when the density is multiplied by the absolute determinant of `A`. -/
theorem integral_image_eq_integral_of_eq_abs_det_smul (hs : MeasurableSet s) (hinj : InjOn φ s)
    (hφ : ∀ w ∈ s, HasFDerivWithinAt φ (A w) s w)
    (hf : ∀ w ∈ s, f w = |(A w).det| • g (φ w)) :
    ∫ z in φ '' s, g z ∂μ = ∫ w in s, f w ∂μ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs hφ hinj]
  exact setIntegral_congr_fun hs fun w hw ↦ (hf w hw).symm

/-- A density is integrable on the image exactly when its pullback is integrable
on the original set. -/
theorem integrableOn_image_iff_of_eq_abs_det_smul (hs : MeasurableSet s) (hinj : InjOn φ s)
    (hφ : ∀ w ∈ s, HasFDerivWithinAt φ (A w) s w)
    (hf : ∀ w ∈ s, f w = |(A w).det| • g (φ w)) :
    IntegrableOn g (φ '' s) μ ↔ IntegrableOn f s μ := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hφ hinj]
  exact integrableOn_congr_fun (fun w hw ↦ (hf w hw).symm) hs

end MeasureTheory.Measure

namespace OpenPartialHomeomorph

variable (σ : OpenPartialHomeomorph E E)

/-- Two representatives of the same density in overlapping charts are integrable
together and have equal integrals. -/
theorem integrableOn_iff_and_integral_eq_of_eq_abs_det_smul
    (hσ : DifferentiableOn ℝ σ σ.source)
    (hf : ∀ x ∈ σ.source, f x = |(fderiv ℝ σ x).det| • g (σ x)) :
    (IntegrableOn f σ.source μ ↔ IntegrableOn g σ.target μ) ∧
    (∫ x in σ.source, f x ∂μ) = ∫ y in σ.target, g y ∂μ := by
  have hm := σ.open_source.measurableSet
  have hφ (x : E) (hx : x ∈ σ.source) :
      HasFDerivWithinAt σ (fderiv ℝ σ x) σ.source x :=
    (hσ.differentiableAt (σ.open_source.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  have hi : σ '' σ.source = σ.target := σ.toPartialEquiv.image_source_eq_target
  rw [← hi]
  exact ⟨(μ.integrableOn_image_iff_of_eq_abs_det_smul hm σ.injOn hφ hf).symm,
    (μ.integral_image_eq_integral_of_eq_abs_det_smul hm σ.injOn hφ hf).symm⟩

end OpenPartialHomeomorph
