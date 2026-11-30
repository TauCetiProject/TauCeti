/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.Pick.Nevanlinna
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Poisson normalization in Cayley coordinates

Removing the boundary Poisson weight turns the imaginary part of the Nevanlinna
integral into the Poisson integral of a real-line measure. The atom at the omitted
circle point supplies the linear term.
-/

public section

open Complex MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The real-line measure with density `π (1 + x ^ 2)`, the reciprocal of the Poisson kernel
at `i`, with respect to `ρ`. -/
noncomputable def _root_.MeasureTheory.Measure.withPoissonDensityInv (ρ : Measure ℝ) :
    Measure ℝ :=
  ρ.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.pi * (1 + x ^ 2))

/-- The measure `ρ.withPoissonDensityInv` has density `π (1 + x ^ 2)` with respect to `ρ`. -/
theorem _root_.MeasureTheory.Measure.withPoissonDensityInv_def (ρ : Measure ℝ) :
    ρ.withPoissonDensityInv =
      ρ.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.pi * (1 + x ^ 2)) := by
  rw [Measure.withPoissonDensityInv]

/-- Removing the Poisson weight from a finite real-line measure gives a Poisson-finite measure. -/
theorem isPoissonFinite_withPoissonDensityInv (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsPoissonFinite ρ.withPoissonDensityInv := by
  rw [isPoissonFinite_iff_lintegral_lt_top, Measure.withPoissonDensityInv_def,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h (x : ℝ) : ENNReal.ofReal (Real.pi * (1 + x ^ 2)) *
      ENNReal.ofReal (1 + x ^ 2)⁻¹ = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  simp only [Pi.mul_apply, h, lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The Poisson integral of the unweighted measure is the imaginary Nevanlinna integral. -/
theorem upperHalfPlanePoissonIntegral_withPoissonDensityInv (ρ : Measure ℝ) (z : ℂ) :
    upperHalfPlanePoissonIntegral ρ.withPoissonDensityInv z =
      ∫ x, (nevanlinnaKernel z x).im ∂ρ := by
  rw [upperHalfPlanePoissonIntegral_def, Measure.withPoissonDensityInv_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (.of_forall fun x ↦ by positivity)]
  congr 1
  funext x
  rw [smul_eq_mul, upperHalfPlanePoissonKernel_eq, nevanlinnaKernel_im]
  field_simp [Real.pi_ne_zero]

/-- The imaginary Cayley Herglotz expression is the Poisson representation with linear
coefficient equal to the mass of the missing boundary point. -/
theorem im_I_mul_herglotzTransform_cayley_eq (μ : Measure Circle) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (I * μ.herglotzTransform ((z - I) / (z + I))).im =
      μ.real {1} * z.im +
        upperHalfPlanePoissonIntegral μ.cayleyPushforward.withPoissonDensityInv z := by
  rw [I_mul_herglotzTransform_cayley_eq μ hz, upperHalfPlanePoissonIntegral_withPoissonDensityInv]
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  have h := integral_im (𝕜 := ℂ) (integrable_nevanlinnaKernel hz μ.cayleyPushforward)
  simpa only [RCLike.im_to_complex] using
    congrArg (fun x ↦ μ.real {1} * z.im + x) h.symm

/-- Weighting by the Poisson factor reverses the removal of the weight. -/
theorem withDensity_withPoissonDensityInv (ν : Measure ℝ) :
    ν.withPoissonDensityInv.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹)) =
      ν := by
  let f (x : ℝ) := ENNReal.ofReal (Real.pi * (1 + x ^ 2))
  have hf : Measurable f := by fun_prop
  have he : (fun x : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹)) =
      fun x ↦ (f x)⁻¹ := funext fun _ ↦ ENNReal.ofReal_inv_of_pos (by positivity)
  rw [he, Measure.withPoissonDensityInv_def]
  exact withDensity_inv_same (μ := ν) hf
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.pi * (1 + x ^ 2))).ne')
    (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

end TauCeti
