/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The holomorphic extension of a Stieltjes function

A Stieltjes representation

`f(t) = a / t + b + ∫ x, (t + x)⁻¹ ∂μ`

makes sense for every complex `z` off the closed negative half-axis: on the slit plane
`ℂ ∖ (-∞, 0]` the kernel `(z + x)⁻¹` is dominated by a multiple of the Stieltjes weight
`(1 + x)⁻¹`, locally uniformly in `z`.  The resulting complex Stieltjes transform
`TauCeti.stieltjesExtension μ a b` is holomorphic on the slit plane, restricts to `f` on
`(0, ∞)`, is symmetric under complex conjugation, and has imaginary part

`Im F(z) = -Im z * (a / |z|² + ∫ x, |z + x|⁻² ∂μ)`,

so that `Im z * Im F(z) ≤ 0`: a Stieltjes function extends to a holomorphic function mapping the
upper half-plane into the closed lower half-plane.  Multiplying by `z`, a complete Bernstein
function extends holomorphically to the slit plane with `0 ≤ Im z * Im G(z)`, i.e. to a Pick
function.  These are the forward halves of the analytic characterizations of Stieltjes and
complete Bernstein functions.  By the identity theorem, the extension is the only holomorphic
function on the slit plane that agrees with `f` on `(0, ∞)`.

## Main declarations

* `TauCeti.stieltjesExtension`: the complex Stieltjes transform of representing data.
* `TauCeti.integrable_inv_add_of_mem_slitPlane`: the complex Stieltjes kernel is integrable at
  every point of the slit plane.
* `TauCeti.hasDerivAt_stieltjesExtension` and `TauCeti.analyticOnNhd_stieltjesExtension`: the
  transform is holomorphic on the slit plane, with derivative `-a / z² - ∫ x, (z + x)⁻² ∂μ`.
* `TauCeti.stieltjesExtension_conj`: the transform commutes with complex conjugation.
* `TauCeti.stieltjesExtension_eq_zero_iff`: the transform vanishes somewhere on the slit plane
  only when its data is zero.
* `TauCeti.im_stieltjesExtension` and `TauCeti.im_mul_im_stieltjesExtension_nonpos`: the
  imaginary part and its sign; `TauCeti.im_mul_stieltjesExtension` and
  `TauCeti.im_mul_im_mul_stieltjesExtension_nonneg` do the same for `z ↦ z F(z)`.
* `TauCeti.RepresentsStieltjes.stieltjesExtension_ofReal` and
  `TauCeti.RepresentsStieltjes.eqOn_stieltjesExtension`: the transform extends the represented
  function, and is its only holomorphic extension to the slit plane.
* `TauCeti.IsStieltjesFunction.exists_analyticOnNhd_slitPlane`: a Stieltjes function extends
  holomorphically to the slit plane with `Im z * Im F(z) ≤ 0`.
* `TauCeti.IsCompleteBernsteinFunction.exists_analyticOnNhd_slitPlane`: a complete Bernstein
  function extends holomorphically to the slit plane with `0 ≤ Im z * Im G(z)`.

## References

* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*,
  de Gruyter, 2nd ed. (2012), Theorem 6.2 and Chapter 7.
-/

public section

noncomputable section

open MeasureTheory Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti

variable {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ} {z : ℂ}

/-- The complex Stieltjes kernel `(z + x)⁻¹` is integrable against a measure carrying an
integrable Stieltjes weight, at every point `z` of the slit plane. -/
theorem integrable_inv_add_of_mem_slitPlane (hμ : Integrable stieltjesWeight μ)
    (hz : z ∈ slitPlane) : Integrable (fun x : ℝ≥0 => (z + ((x : ℝ) : ℂ))⁻¹) μ := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  refine (hμ.const_mul c⁻¹).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_inv, stieltjesWeight_apply, ← mul_inv]
  exact inv_anti₀ (by positivity) (hbound z (Metric.mem_ball_self hc) x)

/-- At a point of the slit plane, the complex Stieltjes kernel is integrable exactly when the
Stieltjes weight is. -/
theorem integrable_inv_add_iff (hz : z ∈ slitPlane) :
    Integrable (fun x : ℝ≥0 => (z + ((x : ℝ) : ℂ))⁻¹) μ ↔ Integrable stieltjesWeight μ := by
  refine ⟨fun h => ?_, fun h => integrable_inv_add_of_mem_slitPlane h hz⟩
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  refine (h.norm.const_mul (1 + ‖z‖)).mono' measurable_stieltjesWeight.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hpos : 0 < ‖z + ((x : ℝ) : ℂ)‖ :=
    lt_of_lt_of_le (by positivity) (hbound z (Metric.mem_ball_self hc) x)
  have hle : ‖z + ((x : ℝ) : ℂ)‖ ≤ (1 + ‖z‖) * (1 + (x : ℝ)) := by
    calc ‖z + ((x : ℝ) : ℂ)‖ ≤ ‖z‖ + (x : ℝ) := by
          simpa using norm_add_le z ((x : ℝ) : ℂ)
      _ ≤ (1 + ‖z‖) * (1 + (x : ℝ)) := by nlinarith [norm_nonneg z, x.coe_nonneg]
  rw [norm_inv, stieltjesWeight_apply, Real.norm_of_nonneg (by positivity)]
  calc (1 + (x : ℝ))⁻¹ = (1 + ‖z‖) * ((1 + ‖z‖) * (1 + (x : ℝ)))⁻¹ := by
        field_simp
    _ ≤ (1 + ‖z‖) * ‖z + ((x : ℝ) : ℂ)‖⁻¹ := by gcongr

/-- The complex Stieltjes integral is complex differentiable on the slit plane, with derivative
`-∫ x, (z + x)⁻² ∂μ`. -/
theorem hasDerivAt_integral_inv_add (hμ : Integrable stieltjesWeight μ) (hz : z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => ∫ x, (w + ((x : ℝ) : ℂ))⁻¹ ∂μ)
      (-∫ x, ((z + ((x : ℝ) : ℂ)) ^ 2)⁻¹ ∂μ) z := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  have hne (w : ℂ) (hw : w ∈ Metric.ball z c) (x : ℝ≥0) : w + ((x : ℝ) : ℂ) ≠ 0 := by
    rw [← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) (hbound w hw x)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : ℝ≥0) => (w + ((x : ℝ) : ℂ))⁻¹)
    (F' := fun (w : ℂ) (x : ℝ≥0) => -((w + ((x : ℝ) : ℂ)) ^ 2)⁻¹)
    (bound := fun x => (c ^ 2)⁻¹ * stieltjesWeight x) (μ := μ)
    (Metric.ball_mem_nhds z hc) (Eventually.of_forall fun _ => by fun_prop)
    (integrable_inv_add_of_mem_slitPlane hμ hz) (by fun_prop)
    (ae_of_all _ fun x w hw => ?_) (hμ.const_mul _)
    (ae_of_all _ fun x w hw => ?_)
  · simpa only [integral_neg] using key.2
  · have h1x : 1 ≤ 1 + (x : ℝ) := by simp
    have hle := hbound w hw x
    rw [norm_neg, norm_inv, norm_pow, stieltjesWeight_apply, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc c ^ 2 * (1 + (x : ℝ)) ≤ (c * (1 + (x : ℝ))) ^ 2 := by nlinarith [sq_nonneg c]
      _ ≤ ‖w + ((x : ℝ) : ℂ)‖ ^ 2 := by gcongr
  · exact (((hasDerivAt_id w).add_const ((x : ℝ) : ℂ)).inv (hne w hw x)).congr_deriv
      (by simp [div_eq_mul_inv])

/-- The **complex Stieltjes transform** of representing data `μ, a, b`:
`z ↦ a / z + b + ∫ x, (z + x)⁻¹ ∂μ`.  It is meaningful on the slit plane `ℂ ∖ (-∞, 0]`, where it
is the holomorphic extension of the Stieltjes function represented by `μ, a, b`. -/
def stieltjesExtension (μ : Measure ℝ≥0) (a b : ℝ≥0) (z : ℂ) : ℂ :=
  ((a : ℝ) : ℂ) / z + ((b : ℝ) : ℂ) + ∫ x, (z + ((x : ℝ) : ℂ))⁻¹ ∂μ

/-- The integral formula for the complex Stieltjes transform. -/
theorem stieltjesExtension_def :
    stieltjesExtension μ a b z =
      ((a : ℝ) : ℂ) / z + ((b : ℝ) : ℂ) + ∫ x, (z + ((x : ℝ) : ℂ))⁻¹ ∂μ := (rfl)

/-- The complex Stieltjes transform is complex differentiable at every point of the slit plane,
with derivative `-a / z² - ∫ x, (z + x)⁻² ∂μ`. -/
theorem hasDerivAt_stieltjesExtension (hμ : Integrable stieltjesWeight μ) (hz : z ∈ slitPlane) :
    HasDerivAt (stieltjesExtension μ a b)
      (-((a : ℝ) : ℂ) / z ^ 2 - ∫ x, ((z + ((x : ℝ) : ℂ)) ^ 2)⁻¹ ∂μ) z := by
  have hdiv : HasDerivAt (fun w : ℂ => ((a : ℝ) : ℂ) / w) (-((a : ℝ) : ℂ) / z ^ 2) z := by
    simpa [div_eq_mul_inv, neg_mul] using
      (hasDerivAt_inv (slitPlane_ne_zero hz)).const_mul ((a : ℝ) : ℂ)
  have hsum := (hdiv.add_const ((b : ℝ) : ℂ)).add (hasDerivAt_integral_inv_add hμ hz)
  rw [sub_eq_add_neg]
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  rw [stieltjesExtension, Pi.add_apply]

/-- The complex Stieltjes transform of the zero measure is `a / z + b`. -/
@[simp]
theorem stieltjesExtension_zero_measure (a b : ℝ≥0) (z : ℂ) :
    stieltjesExtension 0 a b z = ((a : ℝ) : ℂ) / z + ((b : ℝ) : ℂ) := by
  rw [stieltjesExtension, integral_zero_measure, add_zero]

/-- On the slit plane, if the Stieltjes weight is not `μ`-integrable then the complex Stieltjes
transform of `μ` is `a / z + b`, that of the zero measure. -/
theorem stieltjesExtension_of_not_integrable (hμ : ¬Integrable stieltjesWeight μ)
    (hz : z ∈ slitPlane) :
    stieltjesExtension μ a b z = ((a : ℝ) : ℂ) / z + ((b : ℝ) : ℂ) := by
  rw [← stieltjesExtension_zero_measure, stieltjesExtension, stieltjesExtension,
    integral_undef fun h => hμ ((integrable_inv_add_iff hz).mp h), integral_zero_measure]

/-- The complex Stieltjes transform is complex differentiable on the slit plane. -/
theorem differentiableOn_stieltjesExtension :
    DifferentiableOn ℂ (stieltjesExtension μ a b) slitPlane := by
  by_cases hμ : Integrable stieltjesWeight μ
  · exact fun _ hz =>
      (hasDerivAt_stieltjesExtension hμ hz).differentiableAt.differentiableWithinAt
  · -- Without integrability the transform agrees with that of the zero measure.
    refine DifferentiableOn.congr (f := stieltjesExtension 0 a b) (fun w hw => ?_)
      fun w hw => by
        rw [stieltjesExtension_of_not_integrable hμ hw, stieltjesExtension_zero_measure]
    exact (hasDerivAt_stieltjesExtension integrable_zero_measure hw).differentiableAt
      |>.differentiableWithinAt

/-- The complex Stieltjes transform is holomorphic on the slit plane. -/
theorem analyticOnNhd_stieltjesExtension :
    AnalyticOnNhd ℂ (stieltjesExtension μ a b) slitPlane :=
  differentiableOn_stieltjesExtension.analyticOnNhd isOpen_slitPlane

/-- The complex Stieltjes transform commutes with complex conjugation. -/
@[simp]
theorem stieltjesExtension_conj (μ : Measure ℝ≥0) (a b : ℝ≥0) (z : ℂ) :
    stieltjesExtension μ a b (conj z) = conj (stieltjesExtension μ a b z) := by
  simp only [stieltjesExtension, map_add, map_div₀, conj_ofReal, ← integral_conj,
    map_inv₀]

/-- For real `z` (`z.im = 0`) the transform is real. -/
theorem im_stieltjesExtension_eq_zero_of_im_eq_zero (him : z.im = 0) :
    (stieltjesExtension μ a b z).im = 0 :=
  conj_eq_iff_im.mp (by rw [← stieltjesExtension_conj, conj_eq_iff_im.mpr him])

/-- **The imaginary part of the complex Stieltjes transform**:
`Im F(z) = -Im z * (a / |z|² + ∫ x, |z + x|⁻² ∂μ)` when the Stieltjes weight is
`μ`-integrable. -/
theorem im_stieltjesExtension (hμ : Integrable stieltjesWeight μ) :
    (stieltjesExtension μ a b z).im =
      -z.im * ((a : ℝ) / normSq z + ∫ x, (normSq (z + ((x : ℝ) : ℂ)))⁻¹ ∂μ) := by
  by_cases hz : z ∈ slitPlane
  swap
  · -- Off the slit plane `z` is real, so is its transform, and both sides vanish.
    have him := im_eq_zero_of_notMem_slitPlane hz
    rw [him, neg_zero, zero_mul]
    exact im_stieltjesExtension_eq_zero_of_im_eq_zero him
  have hint : (∫ x, (z + ((x : ℝ) : ℂ))⁻¹ ∂μ).im =
      -z.im * ∫ x, (normSq (z + ((x : ℝ) : ℂ)))⁻¹ ∂μ := by
    rw [← integral_const_mul, ← RCLike.im_to_complex,
      ← integral_im (integrable_inv_add_of_mem_slitPlane hμ hz)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [div_eq_mul_inv, neg_mul]
  rw [stieltjesExtension, add_im, add_im, hint, div_eq_mul_inv, im_ofReal_mul, inv_im,
    ofReal_im]
  ring

/-- **A Stieltjes transform maps the upper half-plane into the closed lower half-plane**, and the
lower half-plane into the closed upper one: `Im z * Im F(z) ≤ 0`. -/
theorem im_mul_im_stieltjesExtension_nonpos (μ : Measure ℝ≥0) (a b : ℝ≥0) (z : ℂ) :
    z.im * (stieltjesExtension μ a b z).im ≤ 0 := by
  by_cases hz : z ∈ slitPlane
  swap
  · rw [im_stieltjesExtension_eq_zero_of_im_eq_zero (im_eq_zero_of_notMem_slitPlane hz), mul_zero]
  have key (ν : Measure ℝ≥0) (hν : Integrable stieltjesWeight ν) :
      z.im * (stieltjesExtension ν a b z).im ≤ 0 := by
    have hP : 0 ≤ (a : ℝ) / normSq z + ∫ x, (normSq (z + ((x : ℝ) : ℂ)))⁻¹ ∂ν :=
      add_nonneg (div_nonneg a.coe_nonneg (normSq_nonneg z))
        (integral_nonneg fun x => inv_nonneg.mpr (normSq_nonneg _))
    rw [im_stieltjesExtension hν]
    nlinarith [mul_nonneg (sq_nonneg z.im) hP]
  by_cases hμ : Integrable stieltjesWeight μ
  · exact key μ hμ
  · rw [stieltjesExtension_of_not_integrable hμ hz, ← stieltjesExtension_zero_measure]
    exact key 0 integrable_zero_measure

/-- The imaginary part of `z` times the complex Stieltjes transform:
`Im (z F(z)) = Im z * (b + ∫ x, x / |z + x|² ∂μ)` when the Stieltjes weight is
`μ`-integrable. -/
theorem im_mul_stieltjesExtension (hμ : Integrable stieltjesWeight μ) :
    (z * stieltjesExtension μ a b z).im =
      z.im * ((b : ℝ) + ∫ x, (x : ℝ) / normSq (z + ((x : ℝ) : ℂ)) ∂μ) := by
  by_cases hz : z ∈ slitPlane
  swap
  · -- Off the slit plane `z` is real, so `z F(z)` is real and both sides vanish.
    have him := im_eq_zero_of_notMem_slitPlane hz
    simp [mul_im, him, im_stieltjesExtension_eq_zero_of_im_eq_zero him]
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  have hint : (z * ∫ x, (z + ((x : ℝ) : ℂ))⁻¹ ∂μ).im =
      z.im * ∫ x, (x : ℝ) / normSq (z + ((x : ℝ) : ℂ)) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← RCLike.im_to_complex,
      ← integral_im ((integrable_inv_add_of_mem_slitPlane hμ hz).const_mul z)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hne : z + ((x : ℝ) : ℂ) ≠ 0 := by
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le (by positivity) (hbound z (Metric.mem_ball_self hc) x)
    have hsplit : z * (z + ((x : ℝ) : ℂ))⁻¹ = 1 - ((x : ℝ) : ℂ) * (z + ((x : ℝ) : ℂ))⁻¹ := by
      field_simp
      ring
    simp only [RCLike.im_to_complex, hsplit, sub_im, one_im, im_ofReal_mul, inv_im, add_im,
      ofReal_im, add_zero]
    ring
  rw [stieltjesExtension, mul_add, mul_add, mul_div_cancel₀ _ hz0, add_im, add_im, hint,
    ofReal_im, mul_comm z, im_ofReal_mul]
  ring

/-- `Im z * Im (z F(z)) ≥ 0`: `z ↦ z F(z)` maps the upper half-plane into the closed upper
half-plane. -/
theorem im_mul_im_mul_stieltjesExtension_nonneg (μ : Measure ℝ≥0) (a b : ℝ≥0) (z : ℂ) :
    0 ≤ z.im * (z * stieltjesExtension μ a b z).im := by
  by_cases hz : z ∈ slitPlane
  swap
  · simp [im_eq_zero_of_notMem_slitPlane hz]
  have key (ν : Measure ℝ≥0) (hν : Integrable stieltjesWeight ν) :
      0 ≤ z.im * (z * stieltjesExtension ν a b z).im := by
    have hP : 0 ≤ (b : ℝ) + ∫ x, (x : ℝ) / normSq (z + ((x : ℝ) : ℂ)) ∂ν :=
      add_nonneg b.coe_nonneg
        (integral_nonneg fun x => div_nonneg x.coe_nonneg (normSq_nonneg _))
    rw [im_mul_stieltjesExtension hν, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) hP
  by_cases hμ : Integrable stieltjesWeight μ
  · exact key μ hμ
  · rw [stieltjesExtension_of_not_integrable hμ hz, ← stieltjesExtension_zero_measure]
    exact key 0 integrable_zero_measure

/-- **The complex Stieltjes transform vanishes only for zero data.**  At a point of the slit
plane, `a / z + b + ∫ x, (z + x)⁻¹ ∂μ` is zero exactly when `a`, `b` and `μ` all are. -/
theorem stieltjesExtension_eq_zero_iff (hμ : Integrable stieltjesWeight μ) (hz : z ∈ slitPlane) :
    stieltjesExtension μ a b z = 0 ↔ a = 0 ∧ b = 0 ∧ μ = 0 := by
  refine ⟨fun h => ?_, fun ⟨ha, hb, hμ0⟩ => by simp [stieltjesExtension, ha, hb, hμ0]⟩
  suffices ha : a = 0 ∧ μ = 0 by
    obtain ⟨ha, hμ0⟩ := ha
    simpa [stieltjesExtension, ha, hμ0] using h
  rcases eq_or_ne z.im 0 with him | him
  · -- On `(0, ∞)` the transform is a sum of three nonnegative reals.
    have ht : 0 < z.re := by
      rcases mem_slitPlane_iff.mp hz with h' | h'
      · exact h'
      · exact absurd him h'
    set t := z.re
    have hzt : z = (t : ℂ) := ext rfl (by simpa using him)
    have hreal : stieltjesExtension μ a b z =
        (((a : ℝ) / t + (b : ℝ) + ∫ x, (t + (x : ℝ))⁻¹ ∂μ : ℝ) : ℂ) := by
      rw [hzt, stieltjesExtension]
      push_cast [← integral_complex_ofReal]
      rfl
    rw [hreal, ofReal_eq_zero] at h
    have hpos (x : ℝ≥0) : 0 < (t + (x : ℝ))⁻¹ := inv_pos.mpr (by positivity)
    have hI := integral_nonneg (μ := μ) fun x => (hpos x).le
    have hat : 0 ≤ (a : ℝ) / t := by positivity
    have hb' := b.coe_nonneg
    refine ⟨?_, MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos
      (Eventually.of_forall hpos) (integrable_inv_add hμ ht) (by linarith)⟩
    have : (a : ℝ) / t = 0 := by linarith
    rw [div_eq_zero_iff, or_iff_left ht.ne'] at this
    exact_mod_cast this
  · -- Off the real axis the imaginary part is `-Im z` times a sum of two nonnegative terms.
    have hz0 : normSq z ≠ 0 := normSq_eq_zero.not.mpr (slitPlane_ne_zero hz)
    have hne (x : ℝ≥0) : normSq (z + ((x : ℝ) : ℂ)) ≠ 0 := by
      rw [Ne, normSq_eq_zero]
      intro h0
      exact him (by simpa using congrArg Complex.im h0)
    have hpos (x : ℝ≥0) : 0 < (normSq (z + ((x : ℝ) : ℂ)))⁻¹ :=
      inv_pos.mpr ((normSq_nonneg _).lt_of_ne' (hne x))
    have hint : Integrable (fun x : ℝ≥0 => (normSq (z + ((x : ℝ) : ℂ)))⁻¹) μ := by
      refine ((integrable_inv_add_of_mem_slitPlane hμ hz).im.const_mul (-z.im⁻¹)).congr
        (ae_of_all _ fun x => ?_)
      simp only [RCLike.im_to_complex, inv_im, add_im, ofReal_im, add_zero]
      field_simp
    have h0 := congrArg Complex.im h
    rw [im_stieltjesExtension hμ, zero_im, mul_eq_zero, neg_eq_zero, or_iff_right him] at h0
    have hI := integral_nonneg (μ := μ) fun x => (hpos x).le
    have ha : 0 ≤ (a : ℝ) / normSq z := div_nonneg a.coe_nonneg (normSq_nonneg z)
    refine ⟨?_, MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos
      (Eventually.of_forall hpos) hint (by linarith)⟩
    have : (a : ℝ) / normSq z = 0 := by linarith
    rw [div_eq_zero_iff, or_iff_left hz0] at this
    exact_mod_cast this

namespace RepresentsStieltjes

/-- The complex Stieltjes transform of a Stieltjes representation of `f` extends `f`: it agrees
with `f` on `(0, ∞)`. -/
-- This is not a simp lemma: `f` does not occur on the left-hand side, so simp cannot infer it.
theorem stieltjesExtension_ofReal (h : RepresentsStieltjes μ a b f) {t : ℝ} (ht : 0 < t) :
    stieltjesExtension μ a b t = f t := by
  rw [h.eq_div_add_add_integral_inv_add ht, stieltjesExtension]
  push_cast [← integral_complex_ofReal]
  congr 1

/-- **Uniqueness of the holomorphic extension.**  A function holomorphic on the slit plane that
agrees on `(0, ∞)` with a represented Stieltjes function is its complex Stieltjes transform. -/
theorem eqOn_stieltjesExtension (h : RepresentsStieltjes μ a b f) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F slitPlane) (hFf : ∀ t : ℝ, 0 < t → F t = f t) :
    EqOn F (stieltjesExtension μ a b) slitPlane :=
  hF.eqOn_slitPlane_of_ofReal_pos_eq analyticOnNhd_stieltjesExtension
    fun t ht => (hFf t ht).trans (h.stieltjesExtension_ofReal ht).symm

end RepresentsStieltjes

/-- **A Stieltjes function extends holomorphically to the slit plane** `ℂ ∖ (-∞, 0]`, and the
extension satisfies `Im z * Im F(z) ≤ 0`: it maps the upper half-plane into the closed lower
half-plane. -/
theorem IsStieltjesFunction.exists_analyticOnNhd_slitPlane (hf : IsStieltjesFunction f) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F slitPlane ∧ (∀ t : ℝ, 0 < t → F t = f t) ∧
      ∀ z ∈ slitPlane, z.im * (F z).im ≤ 0 := by
  obtain ⟨a, b, μ, h⟩ := isStieltjesFunction_iff.mp hf
  exact ⟨stieltjesExtension μ a b, analyticOnNhd_stieltjesExtension,
    fun t ht => h.stieltjesExtension_ofReal ht,
    fun z _ => im_mul_im_stieltjesExtension_nonpos μ a b z⟩

/-- On `(0, ∞)` a complete Bernstein function is `t` times the complex Stieltjes transform of its
representing data. -/
-- This is not a simp lemma: `f` does not occur on the left-hand side, so simp cannot infer it.
theorem RepresentsCompleteBernstein.ofReal_mul_stieltjesExtension
    (h : RepresentsCompleteBernstein μ a b f) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * stieltjesExtension μ a b t = f t := by
  rw [h.representsStieltjes_div.stieltjesExtension_ofReal ht, ← ofReal_mul,
    mul_div_cancel₀ _ ht.ne']

/-- **A complete Bernstein function extends holomorphically to the slit plane** `ℂ ∖ (-∞, 0]`,
and the extension satisfies `0 ≤ Im z * Im G(z)`: it maps the upper half-plane into the closed
upper half-plane. -/
theorem IsCompleteBernsteinFunction.exists_analyticOnNhd_slitPlane
    (hf : IsCompleteBernsteinFunction f) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G slitPlane ∧ (∀ t : ℝ, 0 < t → G t = f t) ∧
      ∀ z ∈ slitPlane, 0 ≤ z.im * (G z).im := by
  obtain ⟨a, b, μ, h⟩ := isCompleteBernsteinFunction_iff.mp hf
  exact ⟨fun z => z * stieltjesExtension μ a b z,
    analyticOnNhd_id.mul analyticOnNhd_stieltjesExtension,
    fun t ht => h.ofReal_mul_stieltjesExtension ht,
    fun z _ => im_mul_im_mul_stieltjesExtension_nonneg μ a b z⟩

end TauCeti

end
