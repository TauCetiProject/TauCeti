/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.Cubic.HallMeyer.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Sharpness of the constants of Hall and Meyer

For the complete cubic spline interpolant `s` of a function `f` of class `C⁴` with
`|f⁽⁴⁾| ≤ L`, on breakpoints with steps at most `h`, the bounds `|f - s| ≤ (5 / 384) L h⁴` and
`|f' - s'| ≤ (1 / 24) L h³` of `TauCeti.completeSpline_error_le_hallMeyer` hold. This file proves
that no smaller constants are possible, already for the meshes `0, 1, …, m` and `L = 1`.

The extremal function is the `2`-periodic Euler spline, whose fourth derivative is alternately `1`
and `-1` on the unit intervals and which is `(y⁴ - 2 y³ + y) / 24` on `[0, 1]`. It vanishes at the
integers, has the value `5 / 384` at `1 / 2` and the slope `1 / 24` at `0`. It is not of class
`C⁴`, and its slopes at the ends of an interval are not zero. The first point is met by a
continuous fourth derivative close to the given one in the mean, the second by multiplication
with `sin (π y / m)`, whose derivatives are small for large `m`. The product `f` vanishes at the
breakpoints and has slope `0` at both ends, so that its complete cubic spline interpolant is `0`
and the error is `f` itself.

## Main statements

* `TauCeti.hallMeyerConst_sharp`: the constants `5 / 384` and `1 / 24` are optimal.

## References

* C. A. Hall and W. W. Meyer, *Optimal error bounds for cubic spline interpolation*,
  J. Approximation Theory 16 (1976), 105–122.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  p. 109, footnote.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace TauCeti

/-! ### Second antiderivatives of functions that are odd about `0` and `1` -/

/-- A continuous function that is odd about `0` and about `1` has a second antiderivative with the
same symmetries. -/
private lemma exists_second_antideriv {w : ℝ → ℝ} (hw : Continuous w)
    (h₀ : ∀ y, w (-y) = -w y) (h₁ : ∀ y, w (2 - y) = -w y) :
    ∃ u u' : ℝ → ℝ, (∀ y, HasDerivAt u (u' y) y) ∧ (∀ y, HasDerivAt u' (w y) y) ∧
      (∀ y, u (-y) = -u y) ∧ ∀ y, u (2 - y) = -u y := by
  have hW (y : ℝ) : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, w t) (w y) y :=
    hw.integral_hasStrictDerivAt 0 y |>.hasDerivAt
  set W : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, w t
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun y ↦ (hW y).continuousAt
  have hU (y : ℝ) : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, W t) (W y) y :=
    hWc.integral_hasStrictDerivAt 0 y |>.hasDerivAt
  set U : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, W t
  have hU0 : U 0 = 0 := intervalIntegral.integral_same
  -- `W` is even about `0` and `1`.
  have hW₀ (y : ℝ) : W (-y) = W y := by
    have := is_const_of_hasDerivAt_zero (f := fun y ↦ W (0 - y) - W y) (fun y ↦ by
      convert ((hW (0 - y)).comp_const_sub 0 y).fun_sub (hW y) using 1
      rw [zero_sub, h₀]
      ring) y 0
    simpa [sub_eq_zero] using this
  have hW₁ (y : ℝ) : W (2 - y) = W y := by
    have := is_const_of_hasDerivAt_zero (f := fun y ↦ W (2 - y) - W y) (fun y ↦ by
      convert ((hW (2 - y)).comp_const_sub 2 y).fun_sub (hW y) using 1
      rw [h₁]
      ring) y 1
    norm_num at this
    linarith
  have hu (y : ℝ) : HasDerivAt (fun y ↦ U y - U 1 * y) (W y - U 1) y := by
    simpa using (hU y).fun_sub ((hasDerivAt_id' y).const_mul (U 1))
  refine ⟨fun y ↦ U y - U 1 * y, fun y ↦ W y - U 1, hu, fun y ↦ (hW y).sub_const _,
    fun y ↦ ?_, fun y ↦ ?_⟩
  · have := is_const_of_hasDerivAt_zero
      (f := fun y ↦ (U (0 - y) - U 1 * (0 - y)) + (U y - U 1 * y)) (fun y ↦ by
        convert ((hu (0 - y)).comp_const_sub 0 y).fun_add (hu y) using 1
        rw [zero_sub, hW₀]
        ring) y 0
    simp only [zero_sub, mul_zero, sub_zero, hU0, add_zero] at this
    linarith
  · have := is_const_of_hasDerivAt_zero
      (f := fun y ↦ (U (2 - y) - U 1 * (2 - y)) + (U y - U 1 * y)) (fun y ↦ by
        convert ((hu (2 - y)).comp_const_sub 2 y).fun_add (hu y) using 1
        rw [hW₁]
        ring) y 1
    norm_num at this
    linarith

/-- If `g` vanishes at `0` and `1` and its derivative varies by at most `η` on `[0, 1]`, then `g'`
and `g` are bounded by `η` there. -/
private lemma abs_le_and_abs_le_of_abs_sub_le {g g' : ℝ → ℝ} {η : ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (h₀ : g 0 = 0) (h₁ : g 1 = 0)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, |g' y - g' z| ≤ η) :
    ∀ y ∈ Icc (0 : ℝ) 1, |g' y| ≤ η ∧ |g y| ≤ η := by
  obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero one_pos
    (fun y _ ↦ (hg y).continuousAt.continuousWithinAt) (h₀.trans h₁.symm) fun y _ ↦ hg y
  have h (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : |g' y| ≤ η := by
    simpa [hξ0] using hη y hy ξ (Ioo_subset_Icc_self hξ)
  refine fun y hy ↦ ⟨h y hy, ?_⟩
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hg z).hasDerivWithinAt) h (left_mem_Icc.2 zero_le_one) hy
  simp only [h₀, sub_zero, Real.norm_eq_abs, abs_of_nonneg hy.1] at this
  exact this.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (h y hy)) hy.2)

/-! ### A smooth approximation of the Euler spline -/

/-- The square wave can be approximated in the mean by continuous functions with the same
symmetries and the same bound. -/
private lemma exists_continuous_approx_square_wave {η : ℝ} (hη : 0 < η) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ y, |w y| ≤ 1) ∧ (∀ y, w (-y) = -w y) ∧
      (∀ y, w (2 - y) = -w y) ∧ ∫ y in (0 : ℝ)..1, |w y - 1| < η := by
  let w (N : ℕ) (y : ℝ) : ℝ := max (-1) (min 1 (N * Real.sin (Real.pi * y)))
  have hc (N : ℕ) : Continuous (w N) := by fun_prop
  have hb (N : ℕ) (y : ℝ) : |w N y| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hneg {N : ℕ} {y z : ℝ} (h : Real.sin (Real.pi * z) = -Real.sin (Real.pi * y)) :
      w N z = -w N y := by
    simp only [w, h, mul_neg, max_def, min_def]
    split_ifs <;> linarith
  have hlim : Tendsto (fun N ↦ ∫ y in (0 : ℝ)..1, |w N y - 1|) atTop (𝓝 0) := by
    suffices Tendsto (fun N ↦ ∫ y in (0 : ℝ)..1, |w N y - 1|) atTop
        (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) by simpa using this
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2)
      (.of_forall fun N ↦ ((hc N).sub continuous_const).abs.aestronglyMeasurable)
      (.of_forall fun N ↦ .of_forall fun y _ ↦ ?_) intervalIntegrable_const ?_
    · rw [Real.norm_eq_abs, abs_abs]
      have := abs_le.1 (hb N y)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with y hy1 hy
      rw [uIoc_of_le zero_le_one] at hy
      have hsin : 0 < Real.sin (Real.pi * y) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hy.1)
        (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne hy.2 hy1))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hsin).eventually_ge_atTop 1]
        with N hN
      simp [w, min_eq_left hN]
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const hη).exists
  refine ⟨w N, hc N, hb N, fun y ↦ hneg ?_, fun y ↦ hneg ?_, hN⟩
  · rw [mul_neg, Real.sin_neg]
  · rw [show Real.pi * (2 - y) = 2 * Real.pi - Real.pi * y by ring, Real.sin_two_pi_sub]

/-- If `E` and `E''` vanish at `0` and `1`, then `E` and `E'` differ on `[0, 1]` from the polynomial
`(y⁴ - 2 y³ + y) / 24` and its derivative by at most the integral of `|E⁽⁴⁾ - 1|`. -/
private lemma abs_sub_euler_le {E E' v v' w : ℝ → ℝ} (hw : Continuous w)
    (hE : ∀ y, HasDerivAt E (E' y) y) (hE' : ∀ y, HasDerivAt E' (v y) y)
    (hv : ∀ y, HasDerivAt v (v' y) y) (hv' : ∀ y, HasDerivAt v' (w y) y)
    (hE0 : E 0 = 0) (hE1 : E 1 = 0) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ∀ y ∈ Icc (0 : ℝ) 1,
      |E' y - (4 * y ^ 3 - 6 * y ^ 2 + 1) / 24| ≤ ∫ y in (0 : ℝ)..1, |w y - 1| ∧
      |E y - (y ^ 4 - 2 * y ^ 3 + y) / 24| ≤ ∫ y in (0 : ℝ)..1, |w y - 1| := by
  -- First compare `E''` with `(y² - y) / 2`.
  have hV := abs_le_and_abs_le_of_abs_sub_le (η := ∫ y in (0 : ℝ)..1, |w y - 1|)
    (g := fun y ↦ v y - (y ^ 2 - y) / 2) (g' := fun y ↦ v' y - (2 * y - 1) / 2)
    (fun y ↦ by
      convert (hv y).sub (((hasDerivAt_pow 2 y).sub (hasDerivAt_id' y)).div_const 2) using 1
      simp) (by simp [hv0]) (by simp [hv1]) fun y hy z hz ↦ by
      have hd (t : ℝ) : HasDerivAt (fun y ↦ v' y - (2 * y - 1) / 2) (w t - 1) t := by
        convert (hv' t).sub ((((hasDerivAt_id' t).const_mul 2).sub_const 1).div_const 2) using 1
        norm_num
      have hint (c d : ℝ) : IntervalIntegrable (fun t ↦ w t - 1) volume c d :=
        (hw.sub continuous_const).intervalIntegrable c d
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hint z y),
        ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_set ?_ (.of_forall fun t ↦ abs_nonneg _) (.of_forall ?_)
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hint 0 1)).abs
      · exact fun t ht ↦ ⟨(le_min hz.1 hy.1).trans_lt ht.1, ht.2.trans (max_le hz.2 hy.2)⟩
  refine abs_le_and_abs_le_of_abs_sub_le (η := ∫ y in (0 : ℝ)..1, |w y - 1|)
    (g := fun y ↦ E y - (y ^ 4 - 2 * y ^ 3 + y) / 24)
    (g' := fun y ↦ E' y - (4 * y ^ 3 - 6 * y ^ 2 + 1) / 24)
    (fun y ↦ by
      convert (hE y).sub ((((hasDerivAt_pow 4 y).sub ((hasDerivAt_pow 3 y).const_mul 2)).add
        (hasDerivAt_id' y)).div_const 24) using 1
      push_cast
      ring) (by simp [hE0]) (by norm_num [hE1]) fun y hy z hz ↦ by
      have hd (t : ℝ) : HasDerivAt (fun y ↦ E' y - (4 * y ^ 3 - 6 * y ^ 2 + 1) / 24)
          (v t - (t ^ 2 - t) / 2) t := by
        convert (hE' t).sub (((((hasDerivAt_pow 3 t).const_mul 4).sub
          ((hasDerivAt_pow 2 t).const_mul 6)).add_const 1).div_const 24) using 1
        push_cast
        ring
      have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t ht ↦ (hV t ht).2) hz hy
      refine this.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hV y hy).2) ?_)
      exact abs_le.2 ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩

/-- There are `2`-periodic functions of class `C⁴` with fourth derivative bounded by `1` that vanish
at the integers and have values at `1 / 2` and slopes at `0` close to `5 / 384` and `1 / 24`. -/
private lemma exists_approx_euler_spline {η : ℝ} (hη : 0 < η) :
    ∃ E : ℝ → ℝ, ContDiff ℝ 4 E ∧ (∀ y, |iteratedDeriv 4 E y| ≤ 1) ∧ Function.Periodic E 2 ∧
      (∀ i : ℕ, E i = 0) ∧ 5 / 384 - η < E (1 / 2) ∧ 1 / 24 - η < deriv E 0 := by
  obtain ⟨w, hwc, hw1, hw₀, hw₂, hwη⟩ := exists_continuous_approx_square_wave hη
  obtain ⟨v, v', hv, hv', hv₀, hv₂⟩ := exists_second_antideriv hwc hw₀ hw₂
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun y ↦ (hv y).continuousAt
  obtain ⟨E, E', hE, hE', hE₀, hE₂⟩ := exists_second_antideriv hvc hv₀ hv₂
  have zero_of {u : ℝ → ℝ} (h₀ : ∀ y, u (-y) = -u y) (h₂ : ∀ y, u (2 - y) = -u y) :
      u 0 = 0 ∧ u 1 = 0 := by
    have e₀ := h₀ 0
    have e₁ := h₂ 1
    norm_num at e₀ e₁
    constructor <;> linarith
  obtain ⟨hE0, hE1⟩ := zero_of hE₀ hE₂
  obtain ⟨hv0, hv1⟩ := zero_of hv₀ hv₂
  have d₁ : deriv E = E' := funext fun y ↦ (hE y).deriv
  have d₂ : deriv E' = v := funext fun y ↦ (hE' y).deriv
  have d₃ : deriv v = v' := funext fun y ↦ (hv y).deriv
  have d₄ : deriv v' = w := funext fun y ↦ (hv' y).deriv
  have hsmooth : ContDiff ℝ 4 E := by
    have c₁ : ContDiff ℝ 1 v' := contDiff_one_iff_deriv.2
      ⟨fun y ↦ (hv' y).differentiableAt, d₄ ▸ hwc⟩
    have c₂ : ContDiff ℝ (1 + 1) v := contDiff_succ_iff_deriv.2
      ⟨fun y ↦ (hv y).differentiableAt, by simp, d₃ ▸ c₁⟩
    have c₃ : ContDiff ℝ (1 + 1 + 1) E' := contDiff_succ_iff_deriv.2
      ⟨fun y ↦ (hE' y).differentiableAt, by simp, d₂ ▸ c₂⟩
    have c₄ : ContDiff ℝ (1 + 1 + 1 + 1) E := contDiff_succ_iff_deriv.2
      ⟨fun y ↦ (hE y).differentiableAt, by simp, d₁ ▸ c₃⟩
    convert c₄ using 1
    norm_num
  have hD := abs_sub_euler_le hwc hE hE' hv hv' hE0 hE1 hv0 hv1
  have hper : Function.Periodic E 2 := fun y ↦ by
    rw [show y + 2 = 2 - -y by ring, hE₂, hE₀, neg_neg]
  refine ⟨E, hsmooth, fun y ↦ ?_, hper, fun i ↦ ?_, ?_, ?_⟩
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero, d₁, d₂, d₃, d₄] using hw1 y
  · obtain ⟨j, rfl | rfl⟩ := i.even_or_odd'
    · simpa [hE0, mul_comm] using hper.nat_mul j 0
    · simpa [hE1, mul_comm, add_comm] using hper.nat_mul j 1
  · have := (abs_le.1 (hD (1 / 2) (by norm_num)).2).1
    norm_num at this
    linarith
  · have := (abs_le.1 (hD 0 (by norm_num)).1).1
    rw [d₁]
    norm_num at this
    linarith

/-! ### Localization -/

/-- A `2`-periodic function `E` of class `C⁴` with `|E⁽⁴⁾| ≤ 1` can be multiplied by
`κ m * sin (π y / m)`, with `κ m → 1`, without violating the bound. -/
private lemma exists_tendsto_abs_iteratedDeriv_le {E : ℝ → ℝ} (hE : ContDiff ℝ 4 E)
    (h4 : ∀ y, |iteratedDeriv 4 E y| ≤ 1) (hper : Function.Periodic E 2) :
    ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 1) ∧ ∀ m ≥ 4, ∀ y,
      |iteratedDeriv 4 (fun y ↦ κ m * (Real.sin (Real.pi / m * y) * E y)) y| ≤ 1 := by
  have hbound (j : ℕ) (hj : j ≤ 4) : ∃ C, ∀ y, |iteratedDeriv j E y| ≤ C := by
    have hp : Function.Periodic (iteratedDeriv j E) 2 := fun y ↦ by
      rw [← congrFun (iteratedDeriv_comp_add_const j E 2) y]
      simp only [hper _]
    simpa using isBounded_iff_forall_norm_le.1
      (hp.isBounded_of_continuous two_ne_zero (hE.continuous_iteratedDeriv j (mod_cast hj)))
  choose! C hC using hbound
  set B := ∑ j ∈ Finset.range 4, |C j|
  have hB (j : ℕ) (hj : j < 4) (y : ℝ) : |iteratedDeriv j E y| ≤ B :=
    ((hC j hj.le y).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hj))
  have _hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨fun m ↦ (1 + 15 * B * (Real.pi / m))⁻¹, ?_, fun m hm y ↦ ?_⟩
  · have : Tendsto (fun m : ℕ ↦ 1 + 15 * B * (Real.pi / m)) atTop (𝓝 (1 + 15 * B * 0)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat Real.pi).const_mul _).const_add 1
    simpa using this.inv₀ (by simp)
  set q := Real.pi / m
  have hm' : (4 : ℝ) ≤ m := mod_cast hm
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one (by linarith)).2 (Real.pi_le_four.trans hm')
  have hsin (i : ℕ) : ‖iteratedDeriv i (fun y ↦ Real.sin (q * y)) y‖ ≤ q ^ i := by
    rw [iteratedDeriv_comp_const_mul Real.contDiff_sin, norm_mul, norm_pow, Real.norm_of_nonneg hq0]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_sin_le_one i _)
  have hsinq (i : ℕ) (hi : i ≠ 0) : ‖iteratedDeriv i (fun y ↦ Real.sin (q * y)) y‖ ≤ q :=
    (hsin i).trans (pow_le_of_le_one hq0 hq1 hi)
  have hsmooth : ContDiff ℝ 4 fun y ↦ Real.sin (q * y) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hprod : |iteratedDeriv 4 (fun y ↦ Real.sin (q * y) * E y) y| ≤ 1 + 15 * B * q := by
    have := norm_iteratedFDeriv_mul_le hsmooth hE y (n := 4) (mod_cast le_rfl)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.sum_range_succ,
      Finset.sum_range_zero] at this
    have h (i : ℕ) (hi : i ≠ 0) (hi4 : i ≤ 4) := mul_le_mul (hsinq i hi)
      (hB (4 - i) (by omega) y) (abs_nonneg _) hq0
    have b₀ := mul_le_mul (hsin 0) (h4 y) (abs_nonneg _) (by positivity)
    have b₁ := h 1 (by norm_num) (by norm_num)
    have b₂ := h 2 (by norm_num) (by norm_num)
    have b₃ := h 3 (by norm_num) (by norm_num)
    have b₄ := h 4 (by norm_num) (by norm_num)
    norm_num [Nat.choose, -iteratedDeriv_zero, -iteratedDeriv_one] at this b₀ b₁ b₂ b₃ b₄ ⊢
    linarith
  have hpos : 0 < 1 + 15 * B * q := by positivity
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.2 hpos)]
  exact inv_mul_le_one_of_le₀ hprod hpos.le

/-- There are functions of class `C⁴` with fourth derivative bounded by `1` that vanish at the
natural numbers, have slope `0` at `0` and `m`, and for which the value or the slope at `m / 2`
exceeds a given number below `5 / 384` or `1 / 24`. -/
private lemma exists_vanishing_lt_abs_iteratedDeriv {k : ℕ} (hk : k ≤ 1) {c : ℝ}
    (hc : c < hallMeyerConst k) :
    ∃ (m : ℕ) (f : ℝ → ℝ), 0 < m ∧ ContDiff ℝ 4 f ∧ (∀ y, |iteratedDeriv 4 f y| ≤ 1) ∧
      (∀ i : ℕ, f i = 0) ∧ deriv f 0 = 0 ∧ deriv f m = 0 ∧ c < |iteratedDeriv k f (m / 2)| := by
  obtain ⟨E, hE, hE4, hper, hEnat, hhalf, hslope⟩ := exists_approx_euler_spline (sub_pos.2 hc)
  have hE0 : E 0 = 0 := by simpa using hEnat 0
  obtain ⟨κ, hκ, hκ4⟩ := exists_tendsto_abs_iteratedDeriv_le hE hE4 hper
  let f (m : ℕ) (y : ℝ) : ℝ := κ m * (Real.sin (Real.pi / m * y) * E y)
  have hf (m : ℕ) : ContDiff ℝ 4 (f m) := contDiff_const.mul
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul hE)
  have hshift (j : ℕ) (y : ℝ) : E (y + 2 * j) = E y := by
    simpa [mul_comm] using hper.nat_mul j y
  have hderiv (m : ℕ) (y : ℝ) : deriv (f m) y = κ m *
      (Real.cos (Real.pi / m * y) * (Real.pi / m) * E y +
        Real.sin (Real.pi / m * y) * deriv E y) := by
    refine HasDerivAt.deriv (HasDerivAt.const_mul _ (HasDerivAt.mul ?_
      (hE.differentiable (by norm_num) y).hasDerivAt))
    simpa using ((hasDerivAt_id' y).const_mul (Real.pi / m)).sin
  -- It suffices to find a mesh for which `f m` or its derivative is large at the middle.
  suffices H : ∃ m ≥ 4, c < |iteratedDeriv k (f m) (m / 2)| by
    obtain ⟨m, hm, hcm⟩ := H
    have hm0 : (m : ℝ) ≠ 0 := mod_cast (by omega : m ≠ 0)
    exact ⟨m, f m, by omega, hf m, hκ4 m hm, fun i ↦ by simp [f, hEnat], by simp [hderiv, hE0],
      by simp [hderiv, hEnat, div_mul_cancel₀ _ hm0], hcm⟩
  have hquarter {m : ℕ} (hm : m ≠ 0) : Real.pi / m * (m / 2) = Real.pi / 2 := by field_simp
  have hbig (t : ℕ → ℕ) (ht : Tendsto t atTop atTop) {v : ℝ} (hv : c < v) :
      ∃ j, 4 ≤ t j ∧ c < κ (t j) * v :=
    ((ht.eventually_ge_atTop 4).and (((hκ.comp ht).mul_const v).eventually_const_lt
      (by simpa using hv))).exists
  interval_cases k
  · obtain ⟨j, hj, hcj⟩ := hbig (fun j ↦ 4 * j + 1)
      (tendsto_atTop_mono (fun j ↦ show j ≤ _ by omega) tendsto_id) (v := E (1 / 2))
      (by simpa using hhalf)
    refine ⟨4 * j + 1, hj, hcj.trans_le ((le_abs_self _).trans_eq ?_)⟩
    simp only [iteratedDeriv_zero, f]
    rw [hquarter (by omega), Real.sin_pi_div_two, one_mul, ← hshift j]
    congr 3
    push_cast
    ring
  · obtain ⟨j, hj, hcj⟩ := hbig (fun j ↦ 4 * j)
      (tendsto_atTop_mono (fun j ↦ show j ≤ _ by omega) tendsto_id) (v := deriv E 0)
      (by simpa using hslope)
    refine ⟨4 * j, hj, hcj.trans_le ((le_abs_self _).trans_eq ?_)⟩
    have hd : deriv E (0 + 2 * j) = deriv E 0 := by
      rw [← deriv_comp_add_const]
      simp only [hshift]
    rw [iteratedDeriv_one, hderiv, hquarter (by omega), Real.sin_pi_div_two, Real.cos_pi_div_two,
      zero_mul, zero_mul, zero_add, one_mul, ← hd]
    congr 3
    push_cast
    ring

/-- **Sharpness of the constants of Hall and Meyer.** The constants `5 / 384` and `1 / 24` in the
bounds of `TauCeti.completeSpline_error_le_hallMeyer` for the function and its first derivative are
optimal: for every smaller constant `c` there are a mesh `0, 1, …, m`, a function `f` of class `C⁴`
with `|f⁽⁴⁾| ≤ 1` on `[0, m]` and a point at which the error of the complete cubic spline
interpolant of `f`, or of its derivative, exceeds `c`. -/
theorem hallMeyerConst_sharp {k : ℕ} (hk : k ≤ 1) {c : ℝ} (hc : c < hallMeyerConst k) :
    ∃ (m : ℕ) (f s : ℝ → ℝ) (y : ℝ), 0 < m ∧ ContDiffOn ℝ 4 f (Icc 0 m) ∧
      (∀ z ∈ Icc (0 : ℝ) m, |iteratedDerivWithin 4 f (Icc 0 m) z| ≤ 1) ∧
      IsCubicSpline (fun i : Fin (m + 1) ↦ (i : ℝ)) s ∧ (∀ i : Fin (m + 1), s i = f i) ∧
      (EndCondition.complete (derivWithin f (Icc 0 m) 0) (derivWithin f (Icc 0 m) m)).Holds
        0 m s ∧ y ∈ Icc (0 : ℝ) m ∧
      c < |iteratedDerivWithin k f (Icc 0 m) y - iteratedDerivWithin k s (Icc 0 m) y| := by
  obtain ⟨m, f, hm, hf, hf4, hfi, hf0, hfm, hcm⟩ := exists_vanishing_lt_abs_iteratedDeriv hk hc
  have hm0 : (0 : ℝ) < m := mod_cast hm
  have hu := uniqueDiffOn_Icc hm0
  have hmid : (m / 2 : ℝ) ∈ Icc (0 : ℝ) m := ⟨by linarith, by linarith⟩
  have hdiff (y : ℝ) : DifferentiableAt ℝ f y := hf.differentiable (by norm_num) y
  refine ⟨m, f, 0, m / 2, hm, hf.contDiffOn, fun z hz ↦ ?_,
    isCubicSpline_iff.2 ⟨contDiffOn_const, fun i ↦ ⟨0, by simp, by simp⟩⟩, fun i ↦ (hfi i).symm,
    ?_, hmid, ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hz]
    exact hf4 z
  · rw [EndCondition.holds_complete, (hdiff 0).derivWithin (hu 0 (left_mem_Icc.2 hm0.le)),
      (hdiff m).derivWithin (hu m (right_mem_Icc.2 hm0.le)), hf0, hfm]
    simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le
      (by exact_mod_cast (by omega : k ≤ 4))) hmid]
    simpa using hcm

end TauCeti
