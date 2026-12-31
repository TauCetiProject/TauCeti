/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Normalized
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hankel translation and convolution

The triangle kernel for the normalized Hankel transform defines a translation on the positive
half-line. Its support restricts the values sampled by a translate to an open interval.
Consequently convolution adds upper bounds on supports.

`hankelConvolution_eq_integral_hankelTranslation` expresses convolution as a superposition of
translates of the second factor, even for the zero default of the Bochner integral.
Translating the first factor instead involves exchanging the integrals. We give this form
pointwise wherever the double integral converges absolutely.

`hankelTranslation_add` gives pointwise additivity when both weighted integrands are integrable.
`hankelConvolution_add_left` and `hankelConvolution_add_right` give additivity in each factor
when both double integrands are integrable.

## References

* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, §4.2, pp. 66–67,
  with their order parameter equal to `ν + 1/2`.
* Prior formalization of the definitions (statement reference only):
  [SFIT](https://github.com/bjbraams/lean-SFIT/blob/33d8c89/SFIT/Hankel/Basic/Convolution.lean).
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-- Translation by `y` against the Hankel triangle kernel of order `ν`. -/
def hankelTranslation (ν y : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ z, f z * hankelTriangleKernel ν x y z ∂hankelMeasure ν

theorem hankelTranslation_def (ν y : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    hankelTranslation ν y f x = ∫ z, f z * hankelTriangleKernel ν x y z ∂hankelMeasure ν :=
  (rfl)

/-- Hankel translation is symmetric in the evaluation point and the translation parameter. -/
theorem hankelTranslation_comm (ν x y : ℝ) (f : ℝ → ℂ) :
    hankelTranslation ν y f x = hankelTranslation ν x f y := by
  simp only [hankelTranslation_def, hankelTriangleKernel_comm ν x y]

variable {ν x y : ℝ} {f g : ℝ → ℂ}

/-- Only values in the open triangle interval contribute to a translate. -/
theorem hankelTranslation_eq_of_ae_eq (h : f =ᵐ[(hankelMeasure ν).restrict
    (Ioo |x - y| (x + y))] g) : hankelTranslation ν y f x = hankelTranslation ν y g x := by
  rw [hankelTranslation_def, hankelTranslation_def]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h] with z hz
  by_cases ht : |x - y| < z ∧ z < x + y
  · rw [hz ht]
  · simp [hankelTriangleKernel_of_not ν ht]

theorem hankelTranslation_congr_ae (h : f =ᵐ[hankelMeasure ν] g) (y : ℝ) :
    hankelTranslation ν y f = hankelTranslation ν y g := by
  funext x
  exact hankelTranslation_eq_of_ae_eq (ae_restrict_of_ae h)

@[simp]
theorem hankelTranslation_zero (ν y : ℝ) : hankelTranslation ν y 0 = 0 := by
  funext x
  simp [hankelTranslation_def]

@[simp]
theorem hankelTranslation_smul (ν y : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    hankelTranslation ν y (c • f) = c • hankelTranslation ν y f := by
  funext x
  simp [hankelTranslation_def, mul_assoc, integral_const_mul]

/-- Hankel translation is additive where both weighted integrands are integrable. -/
theorem hankelTranslation_add
    (hf : Integrable (fun z ↦ f z * hankelTriangleKernel ν x y z) (hankelMeasure ν))
    (hg : Integrable (fun z ↦ g z * hankelTriangleKernel ν x y z) (hankelMeasure ν)) :
    hankelTranslation ν y (f + g) x = hankelTranslation ν y f x + hankelTranslation ν y g x := by
  simp only [hankelTranslation_def, Pi.add_apply, add_mul, integral_add hf hg]

/-- A translate vanishes when the triangle interval misses the support of the input. -/
theorem hankelTranslation_eq_zero_of_ae_eq_zero
    (h : f =ᵐ[(hankelMeasure ν).restrict (Ioo |x - y| (x + y))] 0) :
    hankelTranslation ν y f x = 0 := by
  rw [hankelTranslation_eq_of_ae_eq h, hankelTranslation_zero, Pi.zero_apply]

/-- Hankel convolution, integrating the second factor first. -/
def hankelConvolution (ν : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, ∫ z, f y * g z * hankelTriangleKernel ν x y z ∂hankelMeasure ν ∂hankelMeasure ν

theorem hankelConvolution_def (ν : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    hankelConvolution ν f g x =
      ∫ y, ∫ z, f y * g z * hankelTriangleKernel ν x y z ∂hankelMeasure ν ∂hankelMeasure ν :=
  (rfl)

/-- Convolution is a superposition of translates of the second factor. -/
theorem hankelConvolution_eq_integral_hankelTranslation (ν : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    hankelConvolution ν f g x = ∫ y, f y * hankelTranslation ν y g x ∂hankelMeasure ν := by
  simp only [hankelConvolution_def, hankelTranslation_def, mul_assoc, integral_const_mul]

theorem hankelConvolution_congr_ae {f' g' : ℝ → ℂ} (hf : f =ᵐ[hankelMeasure ν] f')
    (hg : g =ᵐ[hankelMeasure ν] g') : hankelConvolution ν f g = hankelConvolution ν f' g' := by
  funext x
  rw [hankelConvolution_eq_integral_hankelTranslation,
    hankelConvolution_eq_integral_hankelTranslation]
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  rw [hy, hankelTranslation_congr_ae hg]

@[simp]
theorem hankelConvolution_zero_left (ν : ℝ) (g : ℝ → ℂ) : hankelConvolution ν 0 g = 0 := by
  funext x
  simp [hankelConvolution_eq_integral_hankelTranslation]

@[simp]
theorem hankelConvolution_zero_right (ν : ℝ) (f : ℝ → ℂ) : hankelConvolution ν f 0 = 0 := by
  funext x
  simp [hankelConvolution_eq_integral_hankelTranslation]

@[simp]
theorem hankelConvolution_smul_left (ν : ℝ) (c : ℂ) (f g : ℝ → ℂ) :
    hankelConvolution ν (c • f) g = c • hankelConvolution ν f g := by
  funext x
  simp [hankelConvolution_eq_integral_hankelTranslation, mul_assoc, integral_const_mul]

@[simp]
theorem hankelConvolution_smul_right (ν : ℝ) (c : ℂ) (f g : ℝ → ℂ) :
    hankelConvolution ν f (c • g) = c • hankelConvolution ν f g := by
  funext x
  simp [hankelConvolution_eq_integral_hankelTranslation, mul_left_comm _ c, integral_const_mul]

/-- Hankel convolution is additive in the first factor under absolute convergence. -/
theorem hankelConvolution_add_left {f' : ℝ → ℂ}
    (hf : Integrable (Function.uncurry fun y z ↦ f y * g z * hankelTriangleKernel ν x y z)
      ((hankelMeasure ν).prod (hankelMeasure ν)))
    (hf' : Integrable (Function.uncurry fun y z ↦ f' y * g z * hankelTriangleKernel ν x y z)
      ((hankelMeasure ν).prod (hankelMeasure ν))) :
    hankelConvolution ν (f + f') g x = hankelConvolution ν f g x + hankelConvolution ν f' g x := by
  simp only [hankelConvolution_def, Pi.add_apply, add_mul]
  exact integral_integral_add hf hf'

/-- Hankel convolution is additive in the second factor under absolute convergence. -/
theorem hankelConvolution_add_right {g' : ℝ → ℂ}
    (hg : Integrable (Function.uncurry fun y z ↦ f y * g z * hankelTriangleKernel ν x y z)
      ((hankelMeasure ν).prod (hankelMeasure ν)))
    (hg' : Integrable (Function.uncurry fun y z ↦ f y * g' z * hankelTriangleKernel ν x y z)
      ((hankelMeasure ν).prod (hankelMeasure ν))) :
    hankelConvolution ν f (g + g') x = hankelConvolution ν f g x + hankelConvolution ν f g' x := by
  simp only [hankelConvolution_def, Pi.add_apply, mul_add, add_mul]
  exact integral_integral_add hg hg'

/-- Convolution of inputs supported up to radii `a` and `b` vanishes at and beyond `a + b`. -/
theorem hankelConvolution_eq_zero_of_add_le {a b : ℝ}
    (hf : f =ᵐ[(hankelMeasure ν).restrict (Ioi a)] 0)
    (hg : g =ᵐ[(hankelMeasure ν).restrict (Ioi b)] 0) (hx : a + b ≤ x) :
    hankelConvolution ν f g x = 0 := by
  rw [hankelConvolution_eq_integral_hankelTranslation]
  apply integral_eq_zero_of_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hf] with y hy
  rcases lt_or_ge a y with hay | hay
  · simp [hy hay]
  have hs : Ioo |x - y| (x + y) ⊆ Ioi b := by
    intro z hz
    exact lt_of_le_of_lt (le_trans (by linarith : b ≤ x - y) (le_abs_self _)) hz.1
  have ht := ae_restrict_of_ae_restrict_of_subset hs hg
  simp [hankelTranslation_eq_zero_of_ae_eq_zero ht]

/-- Convolution commutes at each point where the double integrand is integrable. -/
theorem hankelConvolution_comm (h : Integrable
    (Function.uncurry fun y z ↦ f y * g z * hankelTriangleKernel ν x y z)
    ((hankelMeasure ν).prod (hankelMeasure ν))) :
    hankelConvolution ν f g x = hankelConvolution ν g f x := by
  rw [hankelConvolution_def, integral_integral_swap h, hankelConvolution_def]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_comm (f y), hankelTriangleKernel_comm_right]

/-- The superposition with translation on the first factor under absolute convergence. -/
theorem hankelConvolution_eq_integral_hankelTranslation_of_integrable (h : Integrable
    (Function.uncurry fun y z ↦ f y * g z * hankelTriangleKernel ν x y z)
    ((hankelMeasure ν).prod (hankelMeasure ν))) :
    hankelConvolution ν f g x = ∫ y, hankelTranslation ν x f y * g y ∂hankelMeasure ν := by
  rw [hankelConvolution_comm h, hankelConvolution_eq_integral_hankelTranslation]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_comm, hankelTranslation_comm]

end TauCeti
