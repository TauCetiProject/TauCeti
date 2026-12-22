/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Function.Jacobian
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

For a finite circle measure `μ`, the real part of its Herglotz transform at the Cayley point
`(z - i) / (z + i)` is the Poisson representation `μ {1} Im z + π P[ν](z)`, where
`dν = (1 + x ^ 2) dρ` for the Cayley pushforward `ρ` of `μ`
(`MeasureTheory.Measure.im_I_mul_herglotzTransform_cayley_eq`).

The boundary Cayley map `C(x) = (x - i)/(x + i)` carries the standard Cauchy distribution
`dx / (π (1 + x ^ 2))` to normalised arc length `dθ / 2π`
(`TauCeti.map_boundaryCayley_cauchyMeasure`), which gives the change of variables
`(1/2π) ∫ f(e^{iθ}) dθ = (1/π) ∫ f(C(x)) dx / (1 + x ^ 2)`
(`TauCeti.integral_normalizedCircleArcLength_eq_integral_comp_boundaryCayley`), with its
almost-everywhere and integrability forms.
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

/-- **The Cayley image of the standard Cauchy distribution is normalised arc length**:
`C_*(dx / (π (1 + x ^ 2))) = dθ / 2π` for the boundary Cayley map `C`. -/
@[simp]
theorem map_boundaryCayley_cauchyMeasure :
    (ProbabilityTheory.cauchyMeasure 0 1).map boundaryCayley = normalizedCircleArcLength := by
  have hA : Measurable cayleyAngle :=
    (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_cayleyAngle x).continuousAt).measurable
  -- The substitution `θ = cayleyAngle x` carries `2 dx / (1 + x ^ 2)` to `dθ` on `(0, 2π)`.
  have hcov := map_withDensity_abs_det_fderiv_eq_addHaar volume (nullMeasurableSet_univ (α := ℝ))
    (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasFDerivAt.hasFDerivWithinAt)
    cayleyAngle_injective.injOn
  simp only [ContinuousLinearMap.det_toSpanSingleton, Measure.restrict_univ, image_univ,
    range_cayleyAngle] at hcov
  have hexp := (measurePreserving_circleExp_restrict_Ioo 0).map_eq
  rw [zero_add] at hexp
  have hd : ProbabilityTheory.cauchyMeasure 0 1 = ENNReal.ofReal (2 * π)⁻¹ •
      volume.withDensity fun x ↦ ENNReal.ofReal |2 * (1 + x ^ 2)⁻¹| := by
    rw [cauchyMeasure_zero_one_eq_smul_upperHalfPlanePoissonMeasure,
      upperHalfPlanePoissonMeasure_eq_withDensity, ← withDensity_smul _ (by fun_prop),
      ← withDensity_smul _ (by fun_prop)]
    congr 1
    ext x
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc (ProbabilityTheory.cauchyMeasure 0 1).map boundaryCayley
      = ENNReal.ofReal (2 * π)⁻¹ • ((volume.withDensity fun x ↦
          ENNReal.ofReal |2 * (1 + x ^ 2)⁻¹|).map cayleyAngle).map Circle.exp := by
        rw [hd, Measure.map_smul _ continuous_boundaryCayley.aemeasurable,
          Measure.map_map Circle.exp.continuous.measurable hA]
        congr 2
        exact funext fun x ↦ (exp_cayleyAngle x).symm
    _ = normalizedCircleArcLength := by rw [hcov, hexp, normalizedCircleArcLength_def]

/-- A property holds almost everywhere for normalised arc length exactly when it holds at `C(x)`
for almost every real `x`, for the boundary Cayley map `C`. -/
theorem ae_normalizedCircleArcLength_iff_ae_boundaryCayley {p : Circle → Prop} :
    (∀ᵐ ζ ∂normalizedCircleArcLength, p ζ) ↔ ∀ᵐ x : ℝ, p (boundaryCayley x) := by
  rw [← map_boundaryCayley_cauchyMeasure,
    cauchyMeasure_zero_one_eq_smul_upperHalfPlanePoissonMeasure,
    measurableEmbedding_boundaryCayley.ae_map_iff,
    Measure.ae_ennreal_smul_measure_iff (by simp [Real.pi_pos])]
  exact ⟨fun h ↦ volume_absolutelyContinuous_upperHalfPlanePoissonMeasure.ae_le h,
    fun h ↦ upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le h⟩

/-- A function is integrable for normalised arc length exactly when its composition with the
boundary Cayley map is integrable for the Poisson measure `dx / (1 + x ^ 2)`. -/
theorem integrable_normalizedCircleArcLength_iff_integrable_comp_boundaryCayley {F : Type*}
    [NormedAddCommGroup F] {f : Circle → F} :
    Integrable f normalizedCircleArcLength ↔
      Integrable (fun x ↦ f (boundaryCayley x)) upperHalfPlanePoissonMeasure := by
  rw [← map_boundaryCayley_cauchyMeasure,
    cauchyMeasure_zero_one_eq_smul_upperHalfPlanePoissonMeasure,
    measurableEmbedding_boundaryCayley.integrable_map_iff,
    integrable_smul_measure (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top]
  rfl

/-- **Change of variables along the boundary Cayley map**: `(1/2π) ∫ f(e^{iθ}) dθ` is
`(1/π) ∫ f(C(x)) dx / (1 + x ^ 2)`. -/
theorem integral_normalizedCircleArcLength_eq_integral_comp_boundaryCayley (f : Circle → E) :
    ∫ ζ, f ζ ∂normalizedCircleArcLength =
      π⁻¹ • ∫ x, f (boundaryCayley x) ∂upperHalfPlanePoissonMeasure := by
  rw [← map_boundaryCayley_cauchyMeasure,
    cauchyMeasure_zero_one_eq_smul_upperHalfPlanePoissonMeasure,
    measurableEmbedding_boundaryCayley.integral_map, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le)]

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
