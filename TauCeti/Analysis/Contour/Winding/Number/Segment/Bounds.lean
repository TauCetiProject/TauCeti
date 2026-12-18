/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Contour.Winding.Number.Segment.Formula
import TauCeti.Analysis.Complex.WindingNormalization
import Mathlib.Analysis.Calculus.Deriv.Linear
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Reparam
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Winding bounds for a straight segment

The winding real part of an oriented segment at a point strictly to its left lies between zero
and one half, and at a point strictly to its right between minus one half and zero. Positivity
follows from the imaginary part of the reciprocal kernel; the logarithm formula bounds the
argument increment by `π`. Affine reparametrization preserves the index and reversal negates it
away from the segment, which gives the bounds on the right.
-/

public section

open Complex MeasureTheory Set
namespace TauCeti.Contour
private theorem windingNumber_unitSegment_re_bounds {q : ℂ} (hq : 0 < q.im) :
    0 < (windingNumber (fun t : ℝ ↦ (t : ℂ)) 0 1 q).re ∧
    (windingNumber (fun t : ℝ ↦ (t : ℂ)) 0 1 q).re < 1 / 2 := by
  have hn := windingNumber_segment_of_im_ne_zero (a := 0) (b := 1)
    (v := 1) (z₀ := 0) one_ne_zero hq.ne'
  simp only [one_mul, add_zero, Complex.ofReal_zero, Complex.ofReal_one] at hn
  have hupper : (windingNumber (fun t : ℝ ↦ (t : ℂ)) 0 1 q).re < 1 / 2 := by
    rw [hn, Complex.re_inv_two_pi_I_mul, Complex.sub_im, Complex.log_im, Complex.log_im]
    have h1 : arg (1 - q) < 0 := arg_neg_iff.mpr (by simp; linarith)
    have h0 := neg_pi_lt_arg (0 - q)
    apply (div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
    linarith
  have hne (t : ℝ) : (t : ℂ) - q ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  have hf : Continuous (fun t : ℝ ↦ ((t : ℂ) - q)⁻¹) :=
    ((Complex.continuous_ofReal).sub continuous_const).inv₀ hne
  have hfi : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) - q)⁻¹) volume 0 1 :=
    hf.continuousOn.intervalIntegrable
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := t))
  have hh : windingNumber (fun t : ℝ ↦ (t : ℂ)) 0 1 q =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t in (0 : ℝ)..1, ((t : ℂ) - q)⁻¹ := by
    apply (windingNumber_eq_integral_of_avoidance
      Complex.continuous_ofReal.continuousOn (fun t _ ↦ sub_ne_zero.mp (hne t)) ?_).trans
    · exact congrArg (fun w ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * w)
        (intervalIntegral.integral_congr fun t _ ↦ by
          rw [(hd t).deriv, mul_one])
    · exact hfi.congr fun t _ ↦ by rw [(hd t).deriv, mul_one]
  have hpos (t : ℝ) : 0 < (((t : ℂ) - q)⁻¹).im := by
    rw [Complex.inv_im]
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
    exact div_pos hq (Complex.normSq_pos.mpr (hne t))
  have hInt : 0 < ∫ t in (0 : ℝ)..1, (((t : ℂ) - q)⁻¹).im :=
    intervalIntegral.integral_pos zero_lt_one (Complex.continuous_im.comp hf).continuousOn
      (fun t _ ↦ (hpos t).le) ⟨0, ⟨le_rfl, zero_le_one⟩, hpos 0⟩
  refine ⟨?_, hupper⟩
  rw [hh, Complex.re_inv_two_pi_I_mul]
  have hIm : (∫ t in (0 : ℝ)..1, ((t : ℂ) - q)⁻¹).im =
      ∫ t in (0 : ℝ)..1, (((t : ℂ) - q)⁻¹).im :=
    (intervalIntegral.intervalIntegral_im hfi).symm
  rw [hIm]
  exact div_pos hInt (mul_pos (by norm_num) Real.pi_pos)

/-- A point strictly left of a directed segment has winding real part between zero and one half. -/
theorem windingNumber_segment_re_mem_Ioo {p q z : ℂ} (hleft : 0 < ((z - p) / (q - p)).im) :
    (windingNumber (fun t : ℝ ↦ p + t • (q - p)) 0 1 z).re ∈ Ioo 0 (1 / 2) := by
  have hv : q - p ≠ 0 := by
    intro h
    simp only [h, div_zero, Complex.zero_im] at hleft
    exact hleft.false
  have he : windingNumber (fun t : ℝ ↦ p + t • (q - p)) 0 1 z =
      windingNumber (fun t : ℝ ↦ (t : ℂ)) 0 1 ((z - p) / (q - p)) := by
    calc
      _ = windingNumber (fun t : ℝ ↦ (q - p) * (t : ℂ) + p) 0 1 z := by
        apply windingNumber_congr_curve
        intro t _
        simp only [Complex.real_smul]
        ring
      _ = windingNumber (fun t : ℝ ↦ (t : ℂ)) 0 1 ((q - p)⁻¹ * (z - p)) :=
        windingNumber_affine_preimage hv
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact windingNumber_unitSegment_re_bounds hleft

/-- An affine parametrization of a straight segment over a nondegenerate interval, in either
orientation, has the winding number of the segment parametrized over `[0, 1]`. -/
theorem windingNumber_segment_interval {p q z : ℂ} {a b : ℝ} (hab : a ≠ b) :
    windingNumber (fun t : ℝ ↦ p + ((t - a) / (b - a)) • (q - p)) a b z =
      windingNumber (fun t : ℝ ↦ p + t • (q - p)) 0 1 z := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  -- The parametrization is the segment over `[0, 1]` read through `t ↦ (t - a) / (b - a)`.
  have hcurve : (fun t : ℝ ↦ p + ((t - a) / (b - a)) • (q - p)) =
      (fun t : ℝ ↦ p + t • (q - p)) ∘ fun t ↦ (b - a)⁻¹ * t + -a / (b - a) := by
    funext t
    simp only [Function.comp_apply]
    congr 2
    ring
  rw [hcurve, windingNumber_comp_mul_add]
  congr 1 <;> field_simp <;> ring

/-- Reversing a straight segment negates its winding number away from that segment. -/
theorem windingNumber_segment_swap {p q z : ℂ} (hz : z ∉ segment ℝ p q) :
    windingNumber (fun t : ℝ ↦ q + t • (p - q)) 0 1 z =
      -windingNumber (fun t : ℝ ↦ p + t • (q - p)) 0 1 z := by
  have hγ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ p + t • (q - p)) 0 1 :=
    (contDiff_const.add (contDiff_id.smul_const (q - p))).contDiffOn.absolutelyContinuousOnInterval
  have hθ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) 0 1 := by
    have h : ContDiffOn ℝ 1 (fun t : ℝ ↦ 1 - t) (uIcc 0 1) := by fun_prop
    exact h.absolutelyContinuousOnInterval
  have h := hγ.windingNumber_comp_of_antitoneOn hθ
    zero_le_one (fun x _ y _ hxy ↦ sub_le_sub_left hxy 1) (by norm_num) (by norm_num)
    (hγ.cauchyPVExistsAt_inv_sub_of_mem_uIcc left_mem_uIcc right_mem_uIcc
      (by simpa only [uIcc_of_le zero_le_one, ← segment_eq_image'] using hz))
  apply Eq.trans _ h
  apply windingNumber_congr_curve
  intro t _
  simp only [Function.comp_apply, Complex.real_smul]
  push_cast
  ring

/-- A point strictly right of a directed segment has winding real part between minus one half and
zero. -/
theorem windingNumber_segment_re_mem_Ioo_of_im_neg {p q z : ℂ}
    (hright : ((z - p) / (q - p)).im < 0) :
    (windingNumber (fun t : ℝ ↦ p + t • (q - p)) 0 1 z).re ∈ Ioo (-(1 / 2)) 0 := by
  have hv : q - p ≠ 0 := by
    intro h
    simp only [h, div_zero, Complex.zero_im] at hright
    exact hright.false
  -- The point lies strictly left of the reversed segment, and off the segment.
  have hleft : 0 < ((z - q) / (p - q)).im := by
    rw [show (z - q) / (p - q) = 1 - (z - p) / (q - p) by
      field_simp [hv, sub_ne_zero.2 (sub_ne_zero.1 hv).symm]; ring, Complex.sub_im,
      Complex.one_im]
    linarith
  have hz : z ∉ segment ℝ p q := by
    rw [segment_eq_image']
    rintro ⟨t, -, rfl⟩
    rw [add_sub_cancel_left, Complex.real_smul, mul_div_cancel_right₀ _ hv,
      Complex.ofReal_im] at hright
    exact hright.false
  have hre := windingNumber_segment_re_mem_Ioo hleft
  rw [windingNumber_segment_swap hz, Complex.neg_re] at hre
  exact ⟨by linarith [hre.2], by linarith [hre.1]⟩


/-- On a nondegenerate cell between `p` and `q`, in either order, where `γ` is affine, the winding
number of `γ` about every point equals that of the straight segment parametrised over `[0, 1]`. -/
theorem windingNumber_eq_of_affine_cell {γ : ℝ → ℂ} {p q : ℝ} {z : ℂ} (hpq : p ≠ q)
    (hsegments : ∀ t ∈ uIcc p q, γ t = γ p + ((t - p) / (q - p)) • (γ q - γ p)) :
    windingNumber γ p q z =
      windingNumber (fun t : ℝ ↦ γ p + t • (γ q - γ p)) 0 1 z := by
  rw [← windingNumber_segment_interval hpq]
  exact windingNumber_congr_curve fun t ht ↦ hsegments t (uIoo_subset_uIcc_self ht)

end TauCeti.Contour
