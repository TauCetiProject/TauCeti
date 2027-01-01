/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Abelian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Abelian theorem for Mellin convolution: an example

Take the kernel `k(u) = u e^{-u}` and the cut power `f(x) = x^{1/2} 1_{[1,∞)}(x)`. The kernel is
in a Mellin strip about `1/2`, with moment `m(1/2) = Γ(1/2) = √π`, and `f` is regularly varying
with index `1/2` and has a left power bound of order `1/2`.

* The convolution is `(k ⋆ f)(x) = x^{1/2} ∫_0^x u^{-1/2} e^{-u} du`, which vanishes for `x ≤ 0`.
* By the Abelian theorem, `(k ⋆ f)(x) / f(x) → √π` and `k ⋆ f` has a left power bound of order
  `1/2`.
* The convolution is positive on all of `(0, ∞)`, so it does not vanish on any interval `(0, a)`:
  a cutoff of the input near `0` need not survive the convolution, whereas the left power bound
  does.
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace TauCeti.Examples.MellinAbelian

/-- The kernel `k(u) = u e^{-u}` is in a Mellin strip about `1/2`. -/
theorem hasMellinStrip_mul_exp_neg :
    HasMellinStrip (fun u ↦ u * exp (-u)) (1 / 2) := by
  have hint : ∀ q < (1 : ℝ),
      IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * (t * exp (-t))) (Ioi 0) := fun q hq ↦ by
    refine (GammaIntegral_convergent (s := 1 - q) (by linarith)).congr_fun
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    rw [show 1 - q - 1 = -q - 1 + 1 by ring]
    simp only [rpow_add_one ht.ne']
    ring
  refine hasMellinStrip_iff.2 ⟨by fun_prop, 1 / 4, by norm_num, ?_, ?_⟩ <;>
    rw [mellinConvergent_neg_iff_integrableOn] <;> exact hint _ (by norm_num)

/-- The Mellin moment of `k(u) = u e^{-u}` at `1/2` is `Γ(1/2) = √π`. -/
theorem mellinMoment_mul_exp_neg :
    mellinMoment (fun u ↦ u * exp (-u)) (1 / 2) = √π := by
  rw [mellinMoment_eq_integral, ← Gamma_one_half_eq, Gamma_eq_integral (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) - 1 + 1 by norm_num, rpow_add_one ht.ne']
  ring

/-- The cut power `x^{1/2} 1_{[1,∞)}(x)` is regularly varying with index `1/2`. -/
theorem isRegularlyVarying_indicator_rpow :
    IsRegularlyVarying (1 / 2) ((Ici 1).indicator fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
  (isRegularlyVarying_rpow (1 / 2)).congr <| by
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [indicator_of_mem (mem_Ici.2 hx)]

/-- The cut power `x^{1/2} 1_{[1,∞)}(x)` has a left power bound of order `1/2`. -/
theorem hasLeftPowerBound_indicator_rpow :
    HasLeftPowerBound ((Ici 1).indicator fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (1 / 2) := by
  refine hasLeftPowerBound_iff.2
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ (1 / 2 : ℝ)).indicator measurableSet_Ici,
      fun _ _ ↦ ⟨1, one_pos, fun x hx ↦ ?_⟩⟩
  have hx0 : 0 ≤ x ^ (1 / 2 : ℝ) := rpow_nonneg hx.1.le _
  have hfx : 0 ≤ (Ici 1).indicator (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) x :=
    indicator_nonneg (fun y hy ↦ rpow_nonneg (zero_le_one.trans (mem_Ici.1 hy)) _) x
  rw [one_mul, abs_of_nonneg hfx]
  exact indicator_le_self' (fun _ _ ↦ hx0) x

/-- The function `u ↦ u^{-1/2} e^{-u}` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2) : ℝ) * exp (-u)) (Ioi 0) :=
  (GammaIntegral_convergent (s := 1 / 2) (by norm_num)).congr_fun
    (fun u _ ↦ by norm_num [mul_comm]) measurableSet_Ioi

/-- The convolution of `k(u) = u e^{-u}` with the cut power `x^{1/2} 1_{[1,∞)}(x)` is
`x^{1/2} ∫_0^x u^{-1/2} e^{-u} du`. For `x ≤ 0` both sides vanish: the input vanishes at
`x / u ≤ 0`, and the real power `x^{1/2}` of a nonpositive `x` is `0`. -/
theorem realMellinConv_eq (x : ℝ) :
    realMellinConv (fun u ↦ u * exp (-u)) ((Ici 1).indicator fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) x =
      x ^ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, u ^ (-(1 / 2) : ℝ) * exp (-u) := by
  rcases le_or_gt x 0 with hx | hx
  · have hpow : x ^ (1 / 2 : ℝ) = 0 := by
      rcases hx.lt_or_eq with hx | rfl
      · rw [rpow_def_of_neg hx, one_div_mul_eq_div, cos_pi_div_two, mul_zero]
      · exact zero_rpow one_half_pos.ne'
    rw [hpow, zero_mul, realMellinConv_eq_integral]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u (hu : 0 < u) ↦ ?_
    rw [indicator_of_notMem (fun h ↦ (div_nonpos_of_nonpos_of_nonneg hx hu.le).not_gt
      (zero_lt_one.trans_le (mem_Ici.1 h))), mul_zero, zero_div]
  rw [realMellinConv_eq_integral, intervalIntegral.integral_of_le hx.le, ← integral_const_mul,
    ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  simp only [indicator, mem_Ici, mem_Iic, one_le_div hu]
  split_ifs
  · rw [div_rpow hx.le hu.le, rpow_neg hu.le]
    field_simp
  · simp

/-- The convolution of `k(u) = u e^{-u}` with the cut power `x^{1/2} 1_{[1,∞)}(x)` is positive at
every `x > 0`. -/
theorem realMellinConv_pos {x : ℝ} (hx : 0 < x) :
    0 < realMellinConv (fun u ↦ u * exp (-u))
      ((Ici 1).indicator fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) x := by
  rw [realMellinConv_eq]
  refine mul_pos (rpow_pos_of_pos hx _) (intervalIntegral.intervalIntegral_pos_of_pos_on ?_
    (fun u hu ↦ mul_pos (rpow_pos_of_pos hu.1 _) (exp_pos _)) hx)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  exact integrableOn_rpow_mul_exp_neg.mono_set Ioc_subset_Ioi_self

/-- By the Abelian theorem the ratio `(k ⋆ f)(x) / f(x)` tends to `m(1/2) = √π`. -/
example : Tendsto (fun x ↦ realMellinConv (fun u ↦ u * exp (-u))
      ((Ici 1).indicator fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) x /
        (Ici 1).indicator (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) x) atTop (𝓝 √π) :=
  mellinMoment_mul_exp_neg ▸ (hasMellinStrip_mul_exp_neg.hasMellinConvRatio
    isRegularlyVarying_indicator_rpow hasLeftPowerBound_indicator_rpow).tendsto

/-- By the Abelian theorem the convolution has a left power bound of order `1/2`. -/
example : HasLeftPowerBound (realMellinConv (fun u ↦ u * exp (-u))
    ((Ici 1).indicator fun x : ℝ ↦ x ^ (1 / 2 : ℝ))) (1 / 2) :=
  hasMellinStrip_mul_exp_neg.hasLeftPowerBound_realMellinConv
    hasLeftPowerBound_indicator_rpow.measurable fun _ hε ↦
      isRegularlyVarying_indicator_rpow.exists_abs_le_rpow_add_rpow
        hasLeftPowerBound_indicator_rpow hε

/-- The convolution vanishes on no interval `(0, a)`, although the input vanishes on `(0, 1)`. -/
example : EqOn ((Ici 1).indicator fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 (Ioo 0 1) ∧
    ∀ a > (0 : ℝ), ¬ EqOn (realMellinConv (fun u ↦ u * exp (-u))
      ((Ici 1).indicator fun x : ℝ ↦ x ^ (1 / 2 : ℝ))) 0 (Ioo 0 a) := by
  refine ⟨fun x hx ↦ indicator_of_notMem (fun h ↦ (not_le.2 hx.2) (mem_Ici.1 h)) _,
    fun a ha h ↦ ?_⟩
  have hpos := realMellinConv_pos (half_pos ha)
  rw [h ⟨half_pos ha, half_lt_self ha⟩, Pi.zero_apply] at hpos
  exact lt_irrefl 0 hpos

end TauCeti.Examples.MellinAbelian
