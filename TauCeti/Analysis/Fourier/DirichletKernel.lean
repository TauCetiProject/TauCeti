/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SineIntegral
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The real kernel of symmetric Fourier truncation

The kernel `2 T sinc (2π T u)` has the bounded primitive `Si (2π T u) / π`.
These real-valued facts are shared by the Dini and Dirichlet–Jordan inversion arguments.
-/

public section

open MeasureTheory Real

namespace TauCeti

/-- The real convolution kernel for symmetric Fourier truncation at height `T`. -/
noncomputable def fourierDirichletKernel (T u : ℝ) : ℝ :=
  2 * T * Real.sinc (2 * π * T * u)

/-- The primitive of `fourierDirichletKernel T` that vanishes at zero. -/
noncomputable def fourierDirichletPrimitive (T u : ℝ) : ℝ :=
  Real.sineIntegral (2 * π * T * u) / π

/-- Defining formula for the Fourier kernel. -/
theorem fourierDirichletKernel_def (T u : ℝ) :
    fourierDirichletKernel T u = 2 * T * Real.sinc (2 * π * T * u) := (rfl)

/-- Defining formula for its primitive in terms of the sine integral. -/
theorem fourierDirichletPrimitive_def (T u : ℝ) :
    fourierDirichletPrimitive T u = Real.sineIntegral (2 * π * T * u) / π := (rfl)

/-- The derivative of the normalized sine integral is the symmetric Fourier kernel. -/
theorem hasDerivAt_fourierDirichletPrimitive (T u : ℝ) :
    HasDerivAt (fourierDirichletPrimitive T) (fourierDirichletKernel T u) u := by
  have h := ((Real.hasDerivAt_sineIntegral (2 * π * T * u)).comp u
    ((hasDerivAt_id u).const_mul (2 * π * T))).div_const π
  simp only [Function.comp_apply, mul_one] at h
  convert h using 1
  · exact funext fun v ↦ fourierDirichletPrimitive_def T v
  · rw [fourierDirichletKernel_def]
    field_simp

/-- The symmetric Fourier kernel is continuous, including at zero. -/
@[fun_prop]
theorem continuous_fourierDirichletKernel (T : ℝ) : Continuous (fourierDirichletKernel T) := by
  unfold fourierDirichletKernel
  fun_prop

/-- The kernel is bounded uniformly in its spatial argument. -/
theorem abs_fourierDirichletKernel_le (T u : ℝ) : |fourierDirichletKernel T u| ≤ 2 * |T| := by
  rw [fourierDirichletKernel, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

/-- Multiplying an integrable function by the Fourier kernel preserves integrability. -/
theorem _root_.MeasureTheory.Integrable.fourierDirichletKernel_smul
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Integrable g) (T : ℝ) :
    Integrable (fun u ↦ fourierDirichletKernel T u • g u) := by
  have hn : Integrable (fun u ↦ ‖g u‖) :=
    hg.mono_eNorm hg.aestronglyMeasurable.norm (.of_forall fun _ ↦ by simp)
  refine (hn.const_mul (2 * |T|)).mono_eNorm
    ((continuous_fourierDirichletKernel T).aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [eNorm_le_iff_norm_le, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (by positivity) (norm_nonneg _)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_fourierDirichletKernel_le T u) (norm_nonneg _)

/-- The primitive of the Fourier kernel is continuous. -/
@[fun_prop]
theorem continuous_fourierDirichletPrimitive (T : ℝ) :
    Continuous (fourierDirichletPrimitive T) := by
  unfold fourierDirichletPrimitive
  fun_prop

/-- The primitive is bounded independently of the truncation height and spatial argument. -/
theorem norm_fourierDirichletPrimitive_le (T u : ℝ) :
    ‖fourierDirichletPrimitive T u‖ ≤ Real.sineIntegral π / π := by
  rw [Real.norm_eq_abs, fourierDirichletPrimitive, abs_div, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sineIntegral_le _) Real.pi_pos.le

end TauCeti
