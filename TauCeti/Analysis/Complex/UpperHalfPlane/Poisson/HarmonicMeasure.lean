/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Harmonic measure of the upper half-plane

For `z` in the upper half-plane `ℂ₊`, the measure `P(z, x) dx` on `ℝ` with density the Poisson
kernel is the **harmonic measure** of `ℂ₊` seen from `z`. It is the Cauchy distribution with
location `Re z` and scale `Im z`, hence a probability measure, and Poisson integrals at `z` are
integrals against it. All these measures have the same integrable functions, those of the Poisson
measure `Π = dx / (1 + x ^ 2)`. This is the form in which convexity and convergence theorems for
probability measures apply to Poisson integrals.

## Main results

* `TauCeti.withDensity_upperHalfPlanePoissonKernel_eq_cauchyMeasure`: `P(z, x) dx` is Mathlib's
  `ProbabilityTheory.cauchyMeasure`, and so
  `TauCeti.isProbabilityMeasure_withDensity_upperHalfPlanePoissonKernel`.
* `TauCeti.withDensity_upperHalfPlanePoissonKernel_le`: `P(z, x) dx ≤ C(z) Π`.
* `TauCeti.integrable_withDensity_upperHalfPlanePoissonKernel_iff`: a function is integrable for
  `P(z, x) dx` exactly when it is integrable for `Π`.
* `TauCeti.integral_withDensity_upperHalfPlanePoissonKernel`: the integral of `g` against
  `P(z, x) dx` is `∫ P(z, x) g(x) dx`.
-/

public section

open MeasureTheory
open scoped ENNReal Real

namespace TauCeti

variable {z : ℂ}

/-- The measure `P(z, x) dx`, for `z` in the upper half-plane, is the Cauchy distribution with
location `Re z` and scale `Im z`. -/
theorem withDensity_upperHalfPlanePoissonKernel_eq_cauchyMeasure (hz : 0 < z.im) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x)) =
      ProbabilityTheory.cauchyMeasure z.re z.im.toNNReal := by
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero _ (Real.toNNReal_pos.2 hz).ne']
  simp_rw [upperHalfPlanePoissonKernel_eq_cauchyPDFReal hz.le, ← ProbabilityTheory.cauchyPDF_def]

/-- The measure `P(z, x) dx`, for `z` in the upper half-plane, is a probability measure. -/
theorem isProbabilityMeasure_withDensity_upperHalfPlanePoissonKernel (hz : 0 < z.im) :
    IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x)) := by
  rw [withDensity_upperHalfPlanePoissonKernel_eq_cauchyMeasure hz]
  infer_instance

/-- The measure `P(z, x) dx`, for `z` in the closed upper half-plane, is at most
`C(z) = 2 (1 + (Re z) ^ 2) max (Im z) (1 / Im z) / π` times the Poisson measure
`dx / (1 + x ^ 2)`. -/
theorem withDensity_upperHalfPlanePoissonKernel_le (hz : 0 ≤ z.im) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x)) ≤
      ENNReal.ofReal (2 * (1 + z.re ^ 2) * max z.im z.im⁻¹ / π) • upperHalfPlanePoissonMeasure := by
  rw [upperHalfPlanePoissonMeasure_eq_withDensity, ← withDensity_smul _ (by fun_prop)]
  refine withDensity_mono (.of_forall fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal (upperHalfPlanePoissonKernel_le hz x)

/-- Lebesgue measure is absolutely continuous with respect to `P(z, x) dx`, for `z` in the upper
half-plane, since the Poisson kernel is positive. -/
theorem volume_absolutelyContinuous_withDensity_upperHalfPlanePoissonKernel (hz : 0 < z.im) :
    volume ≪ volume.withDensity fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x) :=
  withDensity_absolutelyContinuous'
    (measurable_upperHalfPlanePoissonKernel z).ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.2 (upperHalfPlanePoissonKernel_pos hz x)).ne')

/-- For `z` in the upper half-plane, a function is integrable for `P(z, x) dx` exactly when it is
integrable for the Poisson measure `dx / (1 + x ^ 2)`. -/
theorem integrable_withDensity_upperHalfPlanePoissonKernel_iff {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hz : 0 < z.im) :
    Integrable g (volume.withDensity fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x)) ↔
      Integrable g upperHalfPlanePoissonMeasure := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure
    (withDensity_upperHalfPlanePoissonKernel_le hz.le)⟩
  have hm : AEStronglyMeasurable g := hg.aestronglyMeasurable.mono_ac
    (volume_absolutelyContinuous_withDensity_upperHalfPlanePoissonKernel hz)
  have hfin : upperHalfPlanePoissonLIntegral (volume.withDensity fun x ↦ ‖g x‖ₑ) z ≠ ∞ := by
    rw [upperHalfPlanePoissonLIntegral_withDensity hm.eNorm]
    have := hg.2.ne
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (measurable_upperHalfPlanePoissonKernel z).ennreal_ofReal.aemeasurable hm.eNorm] at this
    simpa only [Pi.mul_apply, mul_comm] using this
  rw [integrable_upperHalfPlanePoissonMeasure_iff hm, lt_top_iff_ne_top, Ne,
    upperHalfPlanePoissonLIntegral_eq_top_iff (by simp)]
  rwa [Ne, upperHalfPlanePoissonLIntegral_eq_top_iff hz] at hfin

/-- The integral of `g` against `P(z, x) dx` is `∫ P(z, x) g(x) dx`, for `z` in the closed upper
half-plane. -/
theorem integral_withDensity_upperHalfPlanePoissonKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hz : 0 ≤ z.im) (g : ℝ → E) :
    ∫ x, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x)) =
      ∫ x, upperHalfPlanePoissonKernel z x • g x :=
  MeasureTheory.integral_withDensity_ofReal
    (measurable_upperHalfPlanePoissonKernel z).aemeasurable
    (.of_forall (upperHalfPlanePoissonKernel_nonneg hz)) g

end TauCeti
