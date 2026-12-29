/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.PositiveDefinite.Function.Autocorrelation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The compactly supported Odlyzko kernel

The even test kernel for discriminant bounds is twice the convolution square of a cosine
cut off at its first zeros. This realizes the kernel as a positive-definite function. Its
normalization at zero fixes the discriminant term in the explicit formula, while its
half-line integral determines the contribution of the poles after dilation and division
by the hyperbolic cosine.

See A. M. Odlyzko, *Bounds for discriminants and related estimates for class numbers,
regulators and zeros of zeta functions: a survey of recent results*, §2, (2.4)–(2.5),
for the test function conditions.
-/

public section

noncomputable section

open Real Set MeasureTheory
open scoped Convolution ENNReal

namespace TauCeti

/-- The even Odlyzko kernel of radius one, normalized to take value one at zero. -/
def odlyzkoKernel (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 - |x|) * cos (π * x) + sin (π * |x|) / π else 0

/-- The formula inside and outside the unit interval about zero. -/
theorem odlyzkoKernel_def (x : ℝ) :
    odlyzkoKernel x =
      if |x| ≤ 1 then (1 - |x|) * cos (π * x) + sin (π * |x|) / π else 0 :=
  (rfl)

/-- The defining formula of the Odlyzko kernel on `[-1, 1]`. -/
theorem odlyzkoKernel_of_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    odlyzkoKernel x = (1 - |x|) * cos (π * x) + sin (π * |x|) / π :=
  ite_eq_left hx

/-- On the positive half of its support the kernel has a single trigonometric formula. -/
theorem odlyzkoKernel_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    odlyzkoKernel x = (1 - x) * cos (π * x) + sin (π * x) / π := by
  simp [odlyzkoKernel_def, abs_of_nonneg hx.1, hx.2]

/-- Normalization at the center. -/
@[simp]
theorem odlyzkoKernel_zero : odlyzkoKernel 0 = 1 := by simp [odlyzkoKernel_def]

/-- The kernel vanishes at the right endpoint. -/
@[simp]
theorem odlyzkoKernel_one : odlyzkoKernel 1 = 0 := by simp [odlyzkoKernel_def]

/-- At half radius only the sine term contributes. -/
@[simp]
theorem odlyzkoKernel_inv_two : odlyzkoKernel 2⁻¹ = π⁻¹ := by
  rw [← one_div, ← one_div π]
  norm_num [odlyzkoKernel_def, mul_one_div]

/-- The Odlyzko kernel is even. -/
@[simp]
theorem odlyzkoKernel_neg (x : ℝ) : odlyzkoKernel (-x) = odlyzkoKernel x := by
  simp [odlyzkoKernel_def]

/-- The kernel depends only on the distance from zero. -/
@[simp]
theorem odlyzkoKernel_abs (x : ℝ) : odlyzkoKernel |x| = odlyzkoKernel x := by
  rcases abs_choice x with h | h <;> simp [h]

private theorem odlyzkoKernel_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    odlyzkoKernel x = 0 := by
  rcases hx.eq_or_lt with h | h
  · simp [odlyzkoKernel_def, ← h]
  · simp [odlyzkoKernel_def, h.not_ge]

private theorem hasDerivWithinAt_odlyzkoKernel_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt odlyzkoKernel (-π * (1 - x) * sin (π * x)) (Icc 0 1) x := by
  have h := (hasDerivAt_id' x).const_mul π
  have hd := (((hasDerivAt_id' x).const_sub 1).mul h.cos).add (h.sin.div_const π)
  refine (hd.hasDerivWithinAt.congr_of_mem
    (fun _ hy ↦ odlyzkoKernel_of_mem_Icc hy) hx).congr_deriv ?_
  field_simp
  ring

private theorem hasDerivAt_odlyzkoKernel_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt odlyzkoKernel (-π * max (1 - |x|) 0 * sin (π * x)) x := by
  rw [abs_of_pos hx]
  have he (t : ℝ) (ht : 1 ≤ t) := odlyzkoKernel_eq_zero_of_one_le_abs (ht.trans (le_abs_self t))
  rcases lt_trichotomy x 1 with h | rfl | h
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact (hasDerivWithinAt_odlyzkoKernel_Icc ⟨hx.le, h.le⟩).hasDerivAt (Icc_mem_nhds hx h)
  · have hl := (hasDerivWithinAt_odlyzkoKernel_Icc ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE zero_lt_one)
    have hr : HasDerivWithinAt odlyzkoKernel 0 (Ici 1) 1 :=
      (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt.congr_of_mem he self_mem_Ici
    simp only [sub_self, mul_zero, zero_mul] at hl
    simpa [Iic_union_Ici] using hl.union hr
  · rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero, zero_mul]
    exact ((hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr_of_mem he h.le).hasDerivAt
      (Ici_mem_nhds h)

/-- The derivative of the Odlyzko kernel, including the joins at zero and at radius one. -/
theorem hasDerivAt_odlyzkoKernel (x : ℝ) :
    HasDerivAt odlyzkoKernel (-π * max (1 - |x|) 0 * sin (π * x)) x := by
  have hreflect : odlyzkoKernel ∘ Neg.neg = odlyzkoKernel := funext odlyzkoKernel_neg
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hd := (hasDerivAt_odlyzkoKernel_of_pos (neg_pos.mpr h)).comp x (hasDerivAt_neg _)
    simpa [hreflect] using hd
  · have hr : HasDerivWithinAt odlyzkoKernel 0 (Ici 0) 0 := by
      simpa using (hasDerivWithinAt_odlyzkoKernel_Icc ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE zero_lt_one)
    have hl : HasDerivWithinAt odlyzkoKernel 0 (Iic 0) 0 := by
      have hm : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici 0) := fun _ ht ↦ neg_nonneg.mpr ht
      simpa [hreflect] using hr.comp_of_eq 0 (hasDerivWithinAt_neg _ _) hm neg_zero.symm
    simpa [Iic_union_Ici] using hl.union hr
  · exact hasDerivAt_odlyzkoKernel_of_pos h

/-- The Odlyzko kernel is differentiable on the whole line. -/
theorem differentiable_odlyzkoKernel : Differentiable ℝ odlyzkoKernel :=
  fun x ↦ (hasDerivAt_odlyzkoKernel x).differentiableAt

/-- A continuous formula for the derivative on the whole line. -/
theorem deriv_odlyzkoKernel (x : ℝ) :
    deriv odlyzkoKernel x = -π * max (1 - |x|) 0 * sin (π * x) :=
  (hasDerivAt_odlyzkoKernel x).deriv

/-- The Odlyzko kernel is continuously differentiable on the whole line. -/
@[fun_prop]
theorem contDiff_odlyzkoKernel : ContDiff ℝ 1 odlyzkoKernel := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_odlyzkoKernel x).differentiableAt, ?_⟩
  rw [funext deriv_odlyzkoKernel]
  fun_prop

/-- Continuity of the Odlyzko kernel, including at the cutoff. -/
@[fun_prop]
theorem continuous_odlyzkoKernel : Continuous odlyzkoKernel := contDiff_odlyzkoKernel.continuous

/-- Strict decrease from the central maximum to the edge of the support. -/
theorem strictAntiOn_odlyzkoKernel : StrictAntiOn odlyzkoKernel (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) continuous_odlyzkoKernel.continuousOn
  rw [interior_Icc]
  intro x hx
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
    (mul_lt_of_lt_one_right pi_pos hx.2)
  rw [deriv_odlyzkoKernel, abs_of_pos hx.1, max_eq_left (sub_nonneg.mpr hx.2.le)]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos)
    (sub_pos.mpr hx.2)) hs

/-- The Odlyzko kernel is positive exactly in the open unit interval about zero. -/
@[simp]
theorem odlyzkoKernel_pos_iff {x : ℝ} : 0 < odlyzkoKernel x ↔ |x| < 1 := by
  constructor
  · exact fun h ↦ lt_of_not_ge fun hx ↦ h.ne' (odlyzkoKernel_eq_zero_of_one_le_abs hx)
  · intro hx
    simpa using
      strictAntiOn_odlyzkoKernel ⟨abs_nonneg x, hx.le⟩ ⟨zero_le_one, le_rfl⟩ hx

/-- The Odlyzko kernel is positive on `(-1, 1)`. -/
theorem odlyzkoKernel_pos {x : ℝ} (hx : |x| < 1) : 0 < odlyzkoKernel x :=
  odlyzkoKernel_pos_iff.mpr hx

/-- The kernel is nonnegative everywhere. -/
theorem odlyzkoKernel_nonneg (x : ℝ) : 0 ≤ odlyzkoKernel x := by
  rcases lt_or_ge |x| 1 with h | h
  · exact (odlyzkoKernel_pos_iff.mpr h).le
  · exact (odlyzkoKernel_eq_zero_of_one_le_abs h).ge

/-- The kernel attains its maximum `1` at the center. -/
theorem odlyzkoKernel_le_one (x : ℝ) : odlyzkoKernel x ≤ 1 := by
  rcases le_or_gt |x| 1 with h | h
  · rw [← odlyzkoKernel_abs, ← odlyzkoKernel_zero]
    exact strictAntiOn_odlyzkoKernel.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg x, h⟩
      (abs_nonneg x)
  · rw [odlyzkoKernel_eq_zero_of_one_le_abs h.le]
    exact zero_le_one

/-- The zero set is the complement of the open unit interval about zero. -/
@[simp]
theorem odlyzkoKernel_eq_zero_iff {x : ℝ} : odlyzkoKernel x = 0 ↔ 1 ≤ |x| := by
  rw [← not_lt, ← odlyzkoKernel_pos_iff, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ h.antisymm (odlyzkoKernel_nonneg x)⟩

/-- Global quadratic control of the deficit at the origin. -/
theorem one_sub_odlyzkoKernel_le (x : ℝ) :
    1 - odlyzkoKernel x ≤ π ^ 2 * x ^ 2 / 2 := by
  have hm : MonotoneOn (fun t ↦ odlyzkoKernel t + π ^ 2 * t ^ 2 / 2) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (by fun_prop)
      (fun t _ ↦ ((hasDerivAt_odlyzkoKernel t).add
        (((hasDerivAt_pow 2 t).const_mul (π ^ 2)).div_const 2)).hasDerivWithinAt) ?_
    intro t ht
    have ht₀ : 0 ≤ t := interior_subset ht
    have h : max (1 - |t|) 0 * sin (π * t) ≤ 1 * (π * t) :=
      mul_le_mul_of_nonneg (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one)
        (sin_le (by positivity)) (le_max_right ..) (by positivity)
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  have h := hm self_mem_Ici (abs_nonneg x) (abs_nonneg x)
  simp only [odlyzkoKernel_abs, sq_abs, odlyzkoKernel_zero] at h
  linarith

/-- The nonzero set of the Odlyzko kernel. -/
theorem support_odlyzkoKernel : Function.support odlyzkoKernel = Ioo (-1) 1 := by
  ext x
  simp [Function.mem_support, abs_lt]

/-- The topological support includes the two endpoints. -/
theorem tsupport_odlyzkoKernel : tsupport odlyzkoKernel = Icc (-1) 1 := by
  rw [tsupport, support_odlyzkoKernel, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- Compact support for use in the explicit formula. -/
theorem hasCompactSupport_odlyzkoKernel : HasCompactSupport odlyzkoKernel := by
  rw [HasCompactSupport, tsupport_odlyzkoKernel]
  exact isCompact_Icc

/-- The Odlyzko kernel is integrable on the real line. -/
theorem integrable_odlyzkoKernel : Integrable odlyzkoKernel :=
  continuous_odlyzkoKernel.integrable_of_hasCompactSupport hasCompactSupport_odlyzkoKernel

/-- The integral of the kernel on the positive half-line gives the normalization of the pole
term in the discriminant bound. -/
theorem integral_Ioi_odlyzkoKernel : ∫ x in Ioi 0, odlyzkoKernel x = 4 / π ^ 2 := by
  have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ (1 - t) * sin (π * t) / π - 2 * cos (π * t) / π ^ 2)
        (odlyzkoKernel x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    rw [odlyzkoKernel_of_mem_Icc hx]
    have h := (hasDerivAt_id' x).const_mul π
    refine ((((hasDerivAt_id' x).const_sub 1).mul h.sin).div_const π |>.sub
      ((h.cos.const_mul 2).div_const (π ^ 2))).congr_deriv ?_
    field_simp
    ring
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (s := Ioc 0 1) (fun _ hx ↦ hx.1) ?_, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_odlyzkoKernel.intervalIntegrable ..)]
  · simp only [mul_one, mul_zero, sin_pi, cos_pi, sin_zero, cos_zero]
    ring
  · intro x hx
    have h : 1 < x := lt_of_not_ge fun h ↦ hx.2 ⟨hx.1, h⟩
    exact odlyzkoKernel_eq_zero_iff.mpr (h.le.trans (le_abs_self x))

-- Integrate the product on the overlap of the two cosine windows. The sum of the
-- angles is constant, and the difference has slope 2π.
private theorem odlyzkoKernel_eq_integral {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    odlyzkoKernel x = ∫ t in (x - 1 / 2)..(1 / 2),
      2 * cos (π * t) * cos (π * (x - t)) := by
  have hd (t : ℝ) :
      HasDerivAt (fun u ↦ sin (π * u - π * (x - u)) / (2 * π) + u * cos (π * x))
        (2 * cos (π * t) * cos (π * (x - t))) t := by
    rw [two_mul_cos_mul_cos, ← mul_add, add_sub_cancel]
    have ht := hasDerivAt_id' t
    have h := (ht.const_mul π).sub ((ht.const_sub x).const_mul π)
    refine ((h.sin.div_const (2 * π)).add (ht.mul_const (cos (π * x)))).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hi : Continuous fun t ↦ 2 * cos (π * t) * cos (π * (x - t)) := by fun_prop
  rw [odlyzkoKernel_of_mem_Icc hx, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hi.intervalIntegrable ..)]
  have upper : π * (1 / 2) - π * (x - 1 / 2) = π - π * x := by ring
  have lower : π * (x - 1 / 2) - π * (x - (x - 1 / 2)) = π * x - π := by ring
  rw [upper, sin_pi_sub, lower, sin_sub_pi]
  ring

/-- The cosine truncated at its first zeros, whose convolution square gives half the
Odlyzko kernel. -/
def odlyzkoCosine : ℝ → ℝ :=
  (Icc (-(1 / 2)) (1 / 2)).indicator fun t ↦ cos (π * t)

/-- The indicator formula for the truncated cosine. -/
theorem odlyzkoCosine_def :
    odlyzkoCosine = (Icc (-(1 / 2)) (1 / 2)).indicator fun t ↦ cos (π * t) :=
  (rfl)

/-- The truncated cosine is even. -/
@[simp]
theorem odlyzkoCosine_neg (t : ℝ) : odlyzkoCosine (-t) = odlyzkoCosine t := by
  simp only [odlyzkoCosine_def, indicator, mem_Icc, ← abs_le, abs_neg, mul_neg, cos_neg]

/-- The truncated cosine is `cos (π x)` on `[-1/2, 1/2]`. -/
theorem odlyzkoCosine_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    odlyzkoCosine x = cos (π * x) :=
  indicator_of_mem (mem_Icc.2 (abs_le.1 hx)) _

/-- The truncated cosine vanishes for `|x| > 1/2`. -/
theorem odlyzkoCosine_of_one_half_lt_abs {x : ℝ} (hx : 1 / 2 < |x|) :
    odlyzkoCosine x = 0 :=
  indicator_of_notMem (fun h ↦ hx.not_ge (abs_le.2 h)) _

/-- The truncated cosine is nonzero exactly on `(-1/2, 1/2)`; at `±1/2` the cosine vanishes. -/
theorem support_odlyzkoCosine :
    Function.support odlyzkoCosine = Ioo (-(1 / 2)) (1 / 2) := by
  ext x
  rw [Function.mem_support, mem_Ioo, ← abs_lt]
  rcases lt_or_ge (1 / 2) |x| with hx | hx
  · simpa [odlyzkoCosine_of_one_half_lt_abs hx] using hx.le
  rw [odlyzkoCosine_of_abs_le hx, ← cos_abs, abs_mul, abs_of_pos pi_pos]
  refine ⟨fun h ↦ hx.lt_of_ne fun hx' ↦ h ?_, fun h ↦ (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'⟩
  · rw [hx', mul_one_div, cos_pi_div_two]
  · nlinarith [abs_nonneg x, pi_pos]
  · nlinarith [pi_pos]

/-- The topological support of the truncated cosine is `[-1/2, 1/2]`. -/
theorem tsupport_odlyzkoCosine : tsupport odlyzkoCosine = Icc (-(1 / 2)) (1 / 2) := by
  rw [tsupport, support_odlyzkoCosine, closure_Ioo (by norm_num)]

/-- The truncated cosine is bounded with compact support, so it lies in every `Lᵖ`. -/
theorem memLp_odlyzkoCosine (p : ℝ≥0∞) : MemLp odlyzkoCosine p volume := by
  rw [odlyzkoCosine_def, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  exact memLp_of_bounded (ae_of_all _ fun t ↦ cos_mem_Icc (π * t)) (by fun_prop) p

private theorem odlyzkoKernel_eq_two_mul_convolution_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    odlyzkoKernel x = 2 * (odlyzkoCosine ⋆ odlyzkoCosine) x := by
  have hprod (t : ℝ) :
      2 * (odlyzkoCosine t • odlyzkoCosine (x - t)) =
        (Icc (x - 1 / 2) (1 / 2)).indicator
          (fun u ↦ 2 * cos (π * u) * cos (π * (x - u))) t := by
    simp only [odlyzkoCosine_def, indicator, mem_Icc, smul_eq_mul]
    split_ifs <;> grind
  rw [convolution_lsmul, ← integral_const_mul, funext hprod, integral_indicator measurableSet_Icc]
  rcases le_or_gt x 1 with h₁ | h₁
  · rw [odlyzkoKernel_eq_integral ⟨hx, h₁⟩, intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  · rw [odlyzkoKernel_eq_zero_iff.mpr (h₁.le.trans (le_abs_self x)),
      Icc_eq_empty_of_lt (by linarith : 1 / 2 < x - 1 / 2), setIntegral_empty]

/-- The Odlyzko kernel is twice the convolution square of the cosine truncated at its
first zeros. -/
theorem odlyzkoKernel_eq_two_mul_convolution (x : ℝ) :
    odlyzkoKernel x = 2 * (odlyzkoCosine ⋆ odlyzkoCosine) x := by
  rcases le_total 0 x with hx | hx
  · exact odlyzkoKernel_eq_two_mul_convolution_of_nonneg hx
  have he := ae_of_all volume odlyzkoCosine_neg
  have key := odlyzkoKernel_eq_two_mul_convolution_of_nonneg (neg_nonneg.mpr hx)
  rwa [odlyzkoKernel_neg, convolution_neg_of_neg_eq _ he he] at key

/-- Positive definiteness of the Odlyzko kernel in the subtraction convention, for use
with the critical-strip positivity criterion. -/
theorem isPositiveDefiniteSub_odlyzkoKernel :
    IsPositiveDefiniteSub fun x ↦ (odlyzkoKernel x : ℂ) := by
  have hp := (memLp_odlyzkoCosine 2).isPositiveDefiniteSub_convolution_neg
  rw [funext odlyzkoCosine_neg] at hp
  have heq : (fun x ↦ (odlyzkoKernel x : ℂ)) =
      fun x ↦ (2 : ℝ) • ((odlyzkoCosine ⋆ odlyzkoCosine) x : ℂ) := by
    funext x
    rw [odlyzkoKernel_eq_two_mul_convolution, Complex.real_smul, Complex.ofReal_mul]
  rw [heq]
  exact hp.real_smul (by norm_num)

end TauCeti
