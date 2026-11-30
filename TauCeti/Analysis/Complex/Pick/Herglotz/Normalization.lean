/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.Pick.Nevanlinna
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Poisson normalization in Cayley coordinates

Removing the boundary Poisson weight turns the imaginary part of the Nevanlinna
integral into the Poisson integral of a real-line measure. The atom at the omitted
circle point supplies the linear term. The inverse weighting and the atom
reconstruct the original finite circle measure.
-/

public section

open Complex MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- Undo the Poisson weight on a real-line measure in Cayley coordinates. -/
noncomputable def _root_.MeasureTheory.Measure.unweightCayley (ρ : Measure ℝ) : Measure ℝ :=
  ρ.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.pi * (1 + x ^ 2))

/-- Removing the Poisson weight from a finite real-line measure gives a Poisson-finite measure. -/
theorem isPoissonFinite_unweightCayley (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsPoissonFinite ρ.unweightCayley := by
  rw [isPoissonFinite_iff_lintegral_lt_top, Measure.unweightCayley,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h (x : ℝ) : ENNReal.ofReal (Real.pi * (1 + x ^ 2)) *
      ENNReal.ofReal (1 + x ^ 2)⁻¹ = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  simp only [Pi.mul_apply, h, lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The Poisson integral of the unweighted measure is the imaginary Nevanlinna integral. -/
theorem upperHalfPlanePoissonIntegral_unweightCayley (ρ : Measure ℝ) (z : ℂ) :
    upperHalfPlanePoissonIntegral ρ.unweightCayley z =
      ∫ x, (nevanlinnaKernel z x).im ∂ρ := by
  rw [upperHalfPlanePoissonIntegral_def, Measure.unweightCayley,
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
      μ.real {1} * z.im + upperHalfPlanePoissonIntegral μ.cayleyPushforward.unweightCayley z := by
  rw [I_mul_herglotzTransform_cayley_eq μ hz, upperHalfPlanePoissonIntegral_unweightCayley]
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  have h := integral_im (𝕜 := ℂ) (integrable_nevanlinnaKernel hz μ.cayleyPushforward)
  simpa only [RCLike.im_to_complex] using
    congrArg (fun x ↦ μ.real {1} * z.im + x) h.symm

/-- Reattaching the missing point to a Cayley pushforward recovers the original circle measure. -/
theorem map_boundaryCayley_cayleyPushforward_add_atom (μ : Measure Circle)
    [IsFiniteMeasure μ] :
    μ.cayleyPushforward.map boundaryCayley + μ {1} • Measure.dirac 1 = μ := by
  have : IsFiniteMeasure (μ {1} • Measure.dirac (1 : Circle)) :=
    (Measure.dirac (1 : Circle)).smul_finite (measure_ne_top μ _)
  let ν₁ : FiniteMeasure Circle :=
    ⟨μ.cayleyPushforward.map boundaryCayley + μ {1} • Measure.dirac 1, inferInstance⟩
  let ν₂ : FiniteMeasure Circle := ⟨μ, inferInstance⟩
  have h : ν₁ = ν₂ := by
    refine FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
    change ∫ x, f x ∂(μ.cayleyPushforward.map boundaryCayley + μ {1} • Measure.dirac 1) =
      ∫ x, f x ∂μ
    rw [integral_add_measure (f.integrable _) (f.integrable _),
      integral_map continuous_boundaryCayley.measurable.aemeasurable
        f.continuous.aestronglyMeasurable,
      integral_smul_measure, integral_dirac,
      integral_circle_eq_atom_add_integral_cayleyPushforward μ f f.continuous, add_comm]
    rfl
  exact congrArg FiniteMeasure.toMeasure h

/-- Weighting by the Poisson factor reverses the removal of the weight. -/
theorem withDensity_unweightCayley (ν : Measure ℝ) :
    ν.unweightCayley.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹)) = ν := by
  let f (x : ℝ) := ENNReal.ofReal (Real.pi * (1 + x ^ 2))
  have hf : Measurable f := by fun_prop
  have he : (fun x : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹)) =
      fun x ↦ (f x)⁻¹ := funext fun _ ↦ ENNReal.ofReal_inv_of_pos (by positivity)
  rw [he, Measure.unweightCayley]
  exact withDensity_inv_same (μ := ν) hf
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.pi * (1 + x ^ 2))).ne')
    (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

end TauCeti
