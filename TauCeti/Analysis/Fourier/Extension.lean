/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.MeasureTheory.Integral.Bochner.ComplexExponential

/-!
# The Fourier extension operator of a measure

For a measure `μ` on a real inner product space `E`, the Fourier extension of `g : E → ℂ` is
`fourierExtension μ g x = ∫ ξ, exp (2 π i ⟪x, ξ⟫) * g ξ ∂μ(ξ)`.
It is linear on integrable functions, and the extension of an integrable function is bounded and
continuous. Pushing the surface measure of the unit sphere forward to `E` gives the Fourier
extension from the sphere.

## Main definitions

* `TauCeti.fourierExtension`: the Fourier extension operator of a measure.

## Main results

* `TauCeti.fourierExtension_def`: the integral formula.
* `TauCeti.fourierExtension_zero`, `TauCeti.fourierExtension_add`,
  `TauCeti.fourierExtension_smul`: linearity.
* `TauCeti.norm_fourierExtension_le`, `TauCeti.continuous_fourierExtension`: boundedness and
  continuity.
* `TauCeti.measureReal_div_two_le_norm_fourierExtension_indicator`: a lower bound for indicators
  of sets on which the phase is nearly constant.
* `TauCeti.fourierExtension_map_toSphere`: the Fourier extension from the unit sphere.

## References

* C. Muscalu, W. Schlag, *Classical and Multilinear Harmonic Analysis*, Vol. I, 2013,
  Section 11.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The Fourier extension `∫ ξ, exp (2 π i ⟪x, ξ⟫) * g ξ ∂μ(ξ)` of a function `g` with respect to
a measure `μ`. -/
def fourierExtension (μ : Measure E) (g : E → ℂ) (x : E) : ℂ :=
  ∫ ξ, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * g ξ ∂μ

/-- The integral formula defining the Fourier extension operator. -/
theorem fourierExtension_def (μ : Measure E) (g : E → ℂ) (x : E) :
    fourierExtension μ g x =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * g ξ ∂μ := (rfl)

/-- The Fourier extension of the zero function is zero. -/
@[simp]
theorem fourierExtension_zero (μ : Measure E) (x : E) : fourierExtension μ 0 x = 0 := by
  simp [fourierExtension]

/-- The Fourier extension commutes with scalar multiplication. -/
@[simp]
theorem fourierExtension_smul (μ : Measure E) (c : ℂ) (g : E → ℂ) (x : E) :
    fourierExtension μ (c • g) x = c * fourierExtension μ g x := by
  simp only [fourierExtension, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  ext ξ
  ring

/-- The Fourier extension is bounded by the integral of the norm. -/
theorem norm_fourierExtension_le (μ : Measure E) (g : E → ℂ) (x : E) :
    ‖fourierExtension μ g x‖ ≤ ∫ ξ, ‖g ξ‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

section Measurable

variable [OpensMeasurableSpace E]

/-- The Fourier extension of the sum of two integrable functions is the sum of their Fourier
extensions. -/
@[simp]
theorem fourierExtension_add (μ : Measure E) {g₁ g₂ : E → ℂ} (hg₁ : Integrable g₁ μ)
    (hg₂ : Integrable g₂ μ) (x : E) :
    fourierExtension μ (g₁ + g₂) x = fourierExtension μ g₁ x + fourierExtension μ g₂ x := by
  have hi (g : E → ℂ) (hg : Integrable g μ) :
      Integrable (fun ξ ↦ Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * g ξ) μ := by
    refine hg.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  simp only [fourierExtension, Pi.add_apply, mul_add]
  exact integral_add (hi g₁ hg₁) (hi g₂ hg₂)

/-- The Fourier extension of an integrable function is continuous. -/
theorem continuous_fourierExtension (μ : Measure E) {g : E → ℂ} (hg : Integrable g μ) :
    Continuous (fourierExtension μ g) := by
  have heq : fourierExtension μ g = fun x ↦
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * g ξ ∂μ :=
    funext (fourierExtension_def μ g)
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ ↦ ‖g ξ‖) (fun x ↦ ?_) (fun x ↦ ?_) hg.norm
    (ae_of_all _ fun ξ ↦ by fun_prop)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
  · exact ae_of_all _ fun ξ ↦ by
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]

omit [OpensMeasurableSpace E] in
/-- The Fourier extension of the indicator of a measurable set is the integral of the exponential
over that set. -/
theorem fourierExtension_indicator_one (μ : Measure E) {S : Set E} (hS : MeasurableSet S)
    (x : E) :
    fourierExtension μ (S.indicator fun _ ↦ (1 : ℂ)) x =
      ∫ ξ in S, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) ∂μ := by
  rw [fourierExtension_def, ← integral_indicator hS]
  congr 1
  ext ξ
  by_cases hξ : ξ ∈ S <;> simp [hξ]

/-- If the phase `2 π ⟪x, ξ⟫` differs from `φ₀` by at most `π / 3` on a measurable set `S` of
finite measure, then the Fourier extension of the indicator of `S` at `x` has norm at least
`μ.real S / 2`. -/
theorem measureReal_div_two_le_norm_fourierExtension_indicator (μ : Measure E) {S : Set E}
    (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) {φ₀ : ℝ} {x : E}
    (h : ∀ ξ ∈ S, |2 * Real.pi * ⟪x, ξ⟫_ℝ - φ₀| ≤ Real.pi / 3) :
    μ.real S / 2 ≤ ‖fourierExtension μ (S.indicator fun _ ↦ (1 : ℂ)) x‖ := by
  rw [fourierExtension_indicator_one μ hS]
  exact measureReal_div_two_le_norm_setIntegral_exp_mul_I hS hfin (by fun_prop) h

end Measurable

/-- The Fourier extension with respect to the pushforward of the surface measure of the unit sphere
is the integral over the unit sphere. -/
theorem fourierExtension_map_toSphere [FiniteDimensional ℝ E] [BorelSpace E] (g : E → ℂ)
    (x : E) :
    fourierExtension ((volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)) g x =
      ∫ ω : sphere (0 : E) 1,
        Complex.exp ((2 * Real.pi * ⟪x, (ω : E)⟫_ℝ : ℝ) * Complex.I) * g ω
          ∂(volume : Measure E).toSphere :=
  isClosed_sphere.isClosedEmbedding_subtypeVal.integral_map _

end TauCeti
