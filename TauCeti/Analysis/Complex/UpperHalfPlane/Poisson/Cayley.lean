/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Covariance
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# The Poisson integral at `i` as a circle average

The substitution `θ = π + 2 arctan x` (`TauCeti.cayleyAngle`), under which
`e^{iθ} = (x - i)/(x + i)` and `dθ = 2 dx / (1 + x ^ 2)`, carries the unit circle onto the real
line. Under it, the circle average of a function `φ` over the unit circle is the Poisson integral
`∫ P(i, x) φ ((x - i) / (x + i)) dx` at `i`
(`TauCeti.circleAverage_eq_integral_upperHalfPlanePoissonKernel_smul`), and the integrand is
integrable when `φ` is integrable on the circle
(`TauCeti.integrable_upperHalfPlanePoissonKernel_smul_of_circleIntegrable`). For
`φ = h ∘ inverseCayleyCoord` this is the Poisson integral `∫ P(i, x) h(x) dx`
(`TauCeti.circleAverage_comp_inverseCayleyCoord`), and circle integrability of
`h ∘ inverseCayleyCoord` gives integrability of `h` for the Poisson measure `dx / (1 + x ^ 2)`
(`TauCeti.integrable_upperHalfPlanePoissonMeasure_of_circleIntegrable`).

At an arbitrary pole `z` in the upper half-plane, the affine coordinate
`z.re + z.im * inverseCayleyCoord` gives the Poisson integral at `z`
(`TauCeti.circleAverage_comp_affine_inverseCayleyCoord`), and circle integrability is equivalent
to integrability of the Poisson-weighted data
(`TauCeti.circleIntegrable_comp_affine_inverseCayleyCoord_iff`).

For a finite circle measure `μ`, the real part of its Herglotz transform at the Cayley point
`(z - i) / (z + i)` is the Poisson representation `μ {1} Im z + π P[ν](z)`, where
`dν = (1 + x ^ 2) dρ` for the Cayley pushforward `ρ` of `μ`
(`MeasureTheory.Measure.im_I_mul_herglotzTransform_cayley_eq`).
-/

public section

noncomputable section

open Complex MeasureTheory Set
open Real (circleAverage circleAverage_def two_pi_pos)
open scoped Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Cayley change of variables.** For `φ : ℂ → E`, the circle average of `φ` over the unit
circle is the Poisson integral `∫ P(i, x) φ ((x - i) / (x + i)) dx` at `i` of its pullback to the
real line. -/
theorem circleAverage_eq_integral_upperHalfPlanePoissonKernel_smul (φ : ℂ → E) :
    circleAverage φ 0 1 =
      ∫ x : ℝ, upperHalfPlanePoissonKernel I x • φ (((x : ℂ) - I) / ((x : ℂ) + I)) := by
  have himg := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasDerivWithinAt) cayleyAngle_injective.injOn
    (fun θ ↦ φ (circleMap 0 1 θ))
  rw [image_univ, range_cayleyAngle, Measure.restrict_univ] at himg
  rw [circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le,
    integral_Ioc_eq_integral_Ioo, himg, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [circleMap_zero_one, exp_cayleyAngle_mul_I, smul_smul, upperHalfPlanePoissonKernel_I]
  rw [abs_of_pos (by positivity)]
  congr 1
  field_simp

/-- **Integrability under the Cayley change of variables.** If `φ` is integrable on the unit
circle, then its pullback `x ↦ φ ((x - i) / (x + i))` to the real line is integrable against the
Poisson kernel `P(i, x)`. -/
theorem integrable_upperHalfPlanePoissonKernel_smul_of_circleIntegrable {φ : ℂ → E}
    (hφ : CircleIntegrable φ 0 1) :
    Integrable fun x : ℝ ↦ upperHalfPlanePoissonKernel I x • φ (((x : ℂ) - I) / ((x : ℂ) + I)) := by
  have hIoo : IntegrableOn (fun θ ↦ φ (circleMap 0 1 θ)) (Ioo 0 (2 * π)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 hφ).mono_set
      Ioo_subset_Ioc_self
  rw [← range_cayleyAngle, ← image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasDerivWithinAt)
    cayleyAngle_injective.injOn, integrableOn_univ] at hIoo
  refine (hIoo.smul (2 * π)⁻¹).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, circleMap_zero_one, exp_cayleyAngle_mul_I, smul_smul,
    upperHalfPlanePoissonKernel_I]
  rw [abs_of_pos (by positivity)]
  congr 1
  field_simp

/-- **The Cayley change of variables.** For `h : ℝ → E`, the circle average of
`h ∘ inverseCayleyCoord` over the unit circle is the Poisson integral `∫ P(i, x) h(x) dx` at `i`. -/
theorem circleAverage_comp_inverseCayleyCoord (h : ℝ → E) :
    circleAverage (fun w ↦ h (inverseCayleyCoord w)) 0 1 =
      ∫ x, upperHalfPlanePoissonKernel I x • h x := by
  simp [circleAverage_eq_integral_upperHalfPlanePoissonKernel_smul]

/-- **Integrability under the Cayley change of variables.** If `h ∘ inverseCayleyCoord` is
integrable on the unit circle, then `h` is integrable for the Poisson measure `dx / (1 + x ^ 2)`. -/
theorem integrable_upperHalfPlanePoissonMeasure_of_circleIntegrable {h : ℝ → E}
    (hh : CircleIntegrable (fun w ↦ h (inverseCayleyCoord w)) 0 1) :
    Integrable h upperHalfPlanePoissonMeasure := by
  rw [integrable_upperHalfPlanePoissonMeasure_iff_integrable_smul]
  refine ((integrable_upperHalfPlanePoissonKernel_smul_of_circleIntegrable hh).smul π).congr
    (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, inverseCayleyCoord_cayley, ofReal_re, upperHalfPlanePoissonKernel_I,
    smul_smul]
  congr 1
  field_simp

/-- **Circle integrability in affine Cayley coordinates.** Moving the pole from `i` to `z`
transports circle integrability to integrability against the Poisson kernel at `z`. -/
theorem circleIntegrable_comp_affine_inverseCayleyCoord_iff {h : ℝ → E} {z : ℂ}
    (hz : 0 < z.im) :
    CircleIntegrable (fun w ↦ h (z.re + z.im * inverseCayleyCoord w)) 0 1 ↔
      Integrable (fun x ↦ upperHalfPlanePoissonKernel z x • h x) := by
  have haff : Function.Bijective (fun x : ℝ ↦ z.re + z.im * x) :=
    ((Equiv.mulLeft₀ z.im hz.ne').trans (Equiv.addLeft z.re)).bijective
  have hcov (x : ℝ) :
      z.im • (upperHalfPlanePoissonKernel z (z.re + z.im * x) • h (z.re + z.im * x)) =
        upperHalfPlanePoissonKernel I x • h (z.re + z.im * x) := by
    have hc := upperHalfPlanePoissonKernel_add_mul z.re hz.ne' I x
    rw [Complex.re_add_im] at hc
    rw [hc, smul_smul]
    simp [hz.ne']
  have ha := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (((hasDerivAt_id x).const_mul z.im).const_add z.re).hasDerivWithinAt)
    haff.injective.injOn (fun x ↦ upperHalfPlanePoissonKernel z x • h x)
  simp only [id_eq, mul_one, image_univ, haff.surjective.range_eq, integrableOn_univ,
    abs_of_pos hz, hcov] at ha
  rw [ha]
  have hc := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasDerivWithinAt) cayleyAngle_injective.injOn
    (fun θ ↦ h (z.re + z.im * inverseCayleyCoord (circleMap 0 1 θ)))
  simp only [image_univ, range_cayleyAngle, integrableOn_univ, circleMap_zero_one,
    exp_cayleyAngle_mul_I, inverseCayleyCoord_cayley, ofReal_re] at hc
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  simp only [circleMap_zero_one]
  rw [hc]
  have heq : (fun x ↦ |2 * (1 + x ^ 2)⁻¹| • h (z.re + z.im * x)) =
      fun x ↦ (2 * π) • (upperHalfPlanePoissonKernel I x • h (z.re + z.im * x)) := by
    ext x
    rw [upperHalfPlanePoissonKernel_I, smul_smul, abs_of_pos (by positivity)]
    congr 1
    field_simp
  rw [heq]
  exact integrable_smul_iff (f := fun x ↦ upperHalfPlanePoissonKernel I x •
    h (z.re + z.im * x)) (ne_of_gt two_pi_pos)

/-- **The Cayley change of variables at any pole.** The affine inverse Cayley coordinate
`z.re + z.im * inverseCayleyCoord` transports circle averages to Poisson integrals at `z`. -/
theorem circleAverage_comp_affine_inverseCayleyCoord (h : ℝ → E) {z : ℂ}
    (hz : 0 < z.im) :
    circleAverage (fun w ↦ h (z.re + z.im * inverseCayleyCoord w)) 0 1 =
      ∫ x, upperHalfPlanePoissonKernel z x • h x := by
  rw [circleAverage_comp_inverseCayleyCoord (fun x ↦ h (z.re + z.im * x))]
  have haff : Function.Bijective (fun x : ℝ ↦ z.re + z.im * x) :=
    ((Equiv.mulLeft₀ z.im hz.ne').trans (Equiv.addLeft z.re)).bijective
  have ha := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (((hasDerivAt_id x).const_mul z.im).const_add z.re).hasDerivWithinAt)
    haff.injective.injOn (fun x ↦ upperHalfPlanePoissonKernel z x • h x)
  simp only [id_eq, mul_one, image_univ, haff.surjective.range_eq, Measure.restrict_univ] at ha
  rw [ha]
  apply integral_congr_ae
  filter_upwards [] with x
  have hc := upperHalfPlanePoissonKernel_add_mul z.re hz.ne' I x
  rw [Complex.re_add_im] at hc
  rw [abs_of_pos hz, hc, smul_smul]
  simp [hz.ne']

/-- The imaginary Cayley Herglotz expression is the Poisson representation with linear
coefficient equal to the mass of the missing boundary point, and with measure
`dν = (1 + x ^ 2) dρ` for the Cayley pushforward `ρ`. -/
theorem _root_.MeasureTheory.Measure.im_I_mul_herglotzTransform_cayley_eq (μ : Measure Circle)
    [IsFiniteMeasure μ] {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (I * μ.herglotzTransform ((z - I) / (z + I))).im =
      μ.real {1} * z.im + π * upperHalfPlanePoissonIntegral
        (μ.cayleyPushforward.withDensity fun x ↦ ENNReal.ofReal (1 + x ^ 2)) z := by
  rw [I_mul_herglotzTransform_cayley_eq μ hz, ← im_integral_subtractedResolventKernel,
    Measure.integral_subtractedResolventKernel_withDensity _ (ne_of_gt hz)]
  simp

end TauCeti
