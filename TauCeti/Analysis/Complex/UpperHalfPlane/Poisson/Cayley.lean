/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.CayleyAngle

/-!
# The Poisson integral at `i` as a circle average

The substitution `θ = π + 2 arctan x` (`TauCeti.cayleyAngle`), under which
`e^{iθ} = (x - i)/(x + i)` and `dθ = 2 dx / (1 + x ^ 2)`, maps the real line onto `(0, 2π)`, so
`x ↦ e^{iθ}` parametrizes the unit circle minus the point `1`. It pushes the measure
`2 dx / (1 + x ^ 2)` to Lebesgue measure on `(0, 2π)` (`TauCeti.measurePreserving_cayleyAngle`).
Under the substitution, the circle average of a function `φ` over the unit circle is the Poisson
integral `∫ P(i, x) φ ((x - i) / (x + i)) dx` at `i`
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
  have hw : AEMeasurable fun x : ℝ ↦ 2 * (1 + x ^ 2)⁻¹ := by fun_prop
  have hθ := measurePreserving_cayleyAngle.integral_comp measurableEmbedding_cayleyAngle
    fun θ ↦ φ (circleMap 0 1 θ)
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hw (.of_forall fun _ ↦ by positivity)] at hθ
  rw [circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le,
    integral_Ioc_eq_integral_Ioo, ← hθ, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [circleMap_zero_one, exp_cayleyAngle_mul_I, smul_smul, upperHalfPlanePoissonKernel_I]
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
  have hw : AEMeasurable fun x : ℝ ↦ 2 * (1 + x ^ 2)⁻¹ := by fun_prop
  rw [IntegrableOn, ← measurePreserving_cayleyAngle.integrable_comp_emb
    measurableEmbedding_cayleyAngle, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hw
    (.of_forall fun _ ↦ by positivity)] at hIoo
  refine (hIoo.smul (2 * π)⁻¹).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, Function.comp_apply, circleMap_zero_one, exp_cayleyAngle_mul_I,
    smul_smul, upperHalfPlanePoissonKernel_I]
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
