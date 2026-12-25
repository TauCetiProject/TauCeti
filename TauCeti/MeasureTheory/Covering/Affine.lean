/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lebesgue values under affine changes of coordinates

An invertible affine change of coordinates preserves prescribed Lebesgue values of a function
integrable near the point. In particular this applies at specified points, rather than only
almost everywhere. The target can be any normed additive group and the measure any additive
Haar measure on a finite-dimensional real normed space.

The quantitative estimate compares the image of a ball with its containing ball. Its constant
is `(‖A‖ + 1)^n / |det A|`, where `n` is the dimension, and comes from the ratio of the
containing ball's measure to that of the image. It is independent of the radius.
This allows Fourier symbols to be restricted to nonorthogonal lattices using Euclidean
Lebesgue-point hypotheses.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace ContinuousLinearEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  (A : E ≃L[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The mean oscillation after an invertible affine change of coordinates is controlled by
that on a containing ball, with a constant independent of the radius. -/
theorem setAverage_ball_norm_sub_comp_affine_le (b x : E) {r : ℝ} (hr : 0 < r)
    {f : E → F} (v : F)
    (hf : IntegrableOn f (ball (A x + b) ((‖(A : E →L[ℝ] E)‖ + 1) * r)) μ) :
    (⨍ y in ball x r, ‖f (A y + b) - v‖ ∂μ) ≤
      ((‖(A : E →L[ℝ] E)‖ + 1) ^ Module.finrank ℝ E / |(A : E →ₗ[ℝ] E).det|) *
        ⨍ y in ball (A x + b) ((‖(A : E →L[ℝ] E)‖ + 1) * r), ‖f y - v‖ ∂μ := by
  let e := A.toHomeomorph.trans (Homeomorph.addRight b)
  have he (y : E) : e y = A y + b := by simp [e, Homeomorph.trans_apply]
  -- Normalize the coercion of the affine homeomorphism for the change-of-variables lemma.
  have hcoe : (e.toMeasurableEquiv : E → E) = fun y ↦ A y + b := rfl
  have hd : (A : E →ₗ[ℝ] E).det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : μ.map e.toMeasurableEquiv =
      ENNReal.ofReal |(A : E →ₗ[ℝ] E).det⁻¹| • μ := by
    rw [hcoe]
    simpa only [add_comm] using μ.map_affine_addHaar_eq_smul A b
  have havg : (⨍ y in ball x r, ‖f (A y + b) - v‖ ∂μ) =
      ⨍ y in e '' ball x r, ‖f y - v‖ ∂μ := by
    have hpre : e.toMeasurableEquiv ⁻¹' (e '' ball x r) = ball x r :=
      e.toEquiv.preimage_image _
    have h := TauCeti.setAverage_comp_preimage_of_map_eq_smul hmap
        (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero hd)))
        ENNReal.ofReal_ne_top (fun y ↦ ‖f y - v‖) (e '' ball x r)
    rw [hpre] at h
    simpa only [hcoe] using h
  have hsub : e '' ball x r ⊆ ball (A x + b) ((‖(A : E →L[ℝ] E)‖ + 1) * r) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he, mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
    exact ((A : E →L[ℝ] E).le_opNorm (y - x)).trans_lt (by
      have hy' : ‖y - x‖ < r := mem_ball_iff_norm.mp hy
      nlinarith [norm_nonneg (A : E →L[ℝ] E), norm_nonneg (y - x)])
  have hmeasure : μ.real (e '' ball x r) =
      |(A : E →ₗ[ℝ] E).det| * μ.real (ball x r) := by
    have himage : e '' ball x r = (fun y ↦ y + b) '' (A '' ball x r) := by
      rw [Set.image_image]
      exact congrArg (fun g : E → E ↦ g '' ball x r) (funext he)
    simp only [measureReal_def, himage, Set.image_add_right, measure_preimage_add_right,
      μ.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [havg]
  have hratio : μ.real (ball (A x + b) ((‖(A : E →L[ℝ] E)‖ + 1) * r)) / μ.real (e '' ball x r) =
      (‖(A : E →L[ℝ] E)‖ + 1) ^ Module.finrank ℝ E / |(A : E →ₗ[ℝ] E).det| := by
    rw [hmeasure, div_mul_eq_div_div_swap,
      μ.addHaar_real_ball_div_addHaar_real_ball x (A x + b) hr (by positivity),
      mul_div_cancel_right₀ _ hr.ne']
  simpa only [hratio, Pi.sub_apply] using TauCeti.setAverage_le_div_mul_setAverage_of_subset hsub
    measure_ball_lt_top.ne (hf.sub (integrableOn_const measure_ball_lt_top.ne)).norm
    (.of_forall fun _ ↦ norm_nonneg _)

/-- A prescribed Lebesgue value is preserved by precomposition with any invertible affine
map. Local integrability is required only near the image point. -/
theorem tendsto_setAverage_ball_norm_sub_comp_affine (b : E) {f : E → F} {x : E} {v : F}
    (hf : IntegrableAtFilter f (𝓝 (A x + b)) μ)
    (hv : Tendsto (fun r ↦ ⨍ y in ball (A x + b) r, ‖f y - v‖ ∂μ)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ ⨍ y in ball x r, ‖f (A y + b) - v‖ ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hscale : Tendsto (fun r : ℝ ↦ (‖(A : E →L[ℝ] E)‖ + 1) * r)
      (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero (by positivity)).ge
  have hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn f (ball (A x + b) r) μ :=
    (((tendsto_closedBall_smallSets (A x + b)).eventually hf.eventually).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mono
      fun _ h ↦ h.mono_set ball_subset_closedBall
  have hlim := (hv.comp hscale).const_mul
    ((‖(A : E →L[ℝ] E)‖ + 1) ^ Module.finrank ℝ E / |(A : E →ₗ[ℝ] E).det|)
  simp only [mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun _ ↦ average_nonneg (fun _ ↦ norm_nonneg _)) ?_ hlim
  filter_upwards [hscale.eventually hi, self_mem_nhdsWithin] with r hfr hr
  exact A.setAverage_ball_norm_sub_comp_affine_le μ b x hr v hfr

end ContinuousLinearEquiv
