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
The functions may take values in a real normed space.
-/

public section

open MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E → E} {s : Set E} {f g : E → F}

namespace MeasureTheory.Measure

/-- An injective differentiable substitution preserves the integral when the density
is multiplied by the absolute determinant of its derivative. -/
theorem integral_image_eq_integral_of_eq_abs_det_smul (hs : MeasurableSet s) (hinj : InjOn φ s)
    (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hf : ∀ w ∈ s, f w = |(fderiv ℝ φ w).det| • g (φ w)) :
    ∫ z in φ '' s, g z ∂μ = ∫ w in s, f w ∂μ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs
    (fun w hw ↦ (hφ w hw).hasFDerivAt.hasFDerivWithinAt) hinj]
  exact setIntegral_congr_fun hs fun w hw ↦ (hf w hw).symm

/-- A density is integrable on the image exactly when its pullback is integrable
on the original set. -/
theorem integrableOn_image_iff_of_eq_abs_det_smul (hs : MeasurableSet s) (hinj : InjOn φ s)
    (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hf : ∀ w ∈ s, f w = |(fderiv ℝ φ w).det| • g (φ w)) :
    IntegrableOn g (φ '' s) μ ↔ IntegrableOn f s μ := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs
    (fun w hw ↦ (hφ w hw).hasFDerivAt.hasFDerivWithinAt) hinj]
  exact integrableOn_congr_fun (fun w hw ↦ (hf w hw).symm) hs

end MeasureTheory.Measure

namespace OpenPartialHomeomorph

variable (σ : OpenPartialHomeomorph E E)

/-- Integrability on a chart target is equivalent to integrability on the source
after multiplying by the absolute Jacobian. -/
theorem integrableOn_target_iff_integrableOn_abs_det_fderiv_smul
    (hσ : DifferentiableOn ℝ σ σ.source) (g : E → F) :
    IntegrableOn g σ.target μ ↔
      IntegrableOn (fun x ↦ |(fderiv ℝ σ x).det| • g (σ x)) σ.source μ := by
  have hi : σ '' σ.source = σ.target := σ.toPartialEquiv.image_source_eq_target
  rw [← hi]
  exact μ.integrableOn_image_iff_of_eq_abs_det_smul σ.open_source.measurableSet σ.injOn
    (fun _ hx ↦ hσ.differentiableAt (σ.open_source.mem_nhds hx)) (fun _ _ ↦ rfl)

/-- Two representatives of the same density in overlapping charts are integrable
together and have equal integrals. -/
theorem integrableOn_iff_and_integral_eq_of_eq_abs_det_smul
    (hσ : DifferentiableOn ℝ σ σ.source)
    (hf : ∀ x ∈ σ.source, f x = |(fderiv ℝ σ x).det| • g (σ x)) :
    (IntegrableOn f σ.source μ ↔ IntegrableOn g σ.target μ) ∧
    (∫ x in σ.source, f x ∂μ) = ∫ y in σ.target, g y ∂μ := by
  have hm := σ.open_source.measurableSet
  constructor
  · rw [σ.integrableOn_target_iff_integrableOn_abs_det_fderiv_smul μ hσ]
    exact integrableOn_congr_fun (fun _ hx ↦ hf _ hx) hm
  · have hi : σ '' σ.source = σ.target := σ.toPartialEquiv.image_source_eq_target
    rw [← hi]
    exact (μ.integral_image_eq_integral_of_eq_abs_det_smul hm σ.injOn
      (fun _ hx ↦ hσ.differentiableAt (σ.open_source.mem_nhds hx)) hf).symm

end OpenPartialHomeomorph
