/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.MellinTransform.UpperTail
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Mellin transforms of oscillatory tails

For real `κ ≠ 0` the model integral `∫₁^∞ u^{w-1} e^{iκu} du` converges absolutely for `Re w < 0`
and conditionally for `Re w < 1`. Rotating the ray `[1, ∞)` to the vertical ray through `1`, into
the half-plane where `e^{iκu}` decays, gives
`oscTail κ w = i sgn(κ) e^{iκ} ∫₀^∞ (1 + i sgn(κ) y)^{w-1} e^{-|κ| y} dy`,
an entire function of `w` (DLMF §2.5(ii)).

Let `f(t) - e^{iκt^p} ∑_{k<n} b_k t^{-β_k} = O(t^{-Re β_n})` as `t → ∞` for every `n` (DLMF 2.5.18
with `κ ≠ 0`), where `p > 0` and `Re β_k → ∞`. Subtracting `n` terms of the expansion and
integrating them through `oscTail` gives `mellinContOscTop f κ p b β n`, a holomorphic function on
`Re z < Re β_n` that agrees with the tail Mellin transform `∫₁^∞ t^{z-1} f(t) dt` where
`Re z < Re β_k` for all `k ≤ n`. Together these continue the tail transform (DLMF's
`𝓜h₂` of 2.5.24) to an entire function.

## Main definitions

* `TauCeti.oscTail κ w`: the vertical-ray form of `∫₁^∞ u^{w-1} e^{iκu} du`.
* `TauCeti.mellinContOscTop f κ p b β n z`: the tail Mellin transform of `f` continued through
  `n` terms of its oscillatory expansion at `+∞`.

## Main results

* `TauCeti.oscTail_spec`: `oscTail κ` is entire and is the improper integral
  `lim_{T→∞} ∫₁^T u^{w-1} e^{iκu} du` for `Re w < 1`.
* `TauCeti.oscTail_neg_conj`, `TauCeti.oscTail_one`: `oscTail (-κ) (conj w) = conj (oscTail κ w)`
  and `oscTail κ 1 = i e^{iκ}/κ`.
* `TauCeti.oscTail_eq_integral`: for `Re w < 0` the integral converges absolutely and equals
  `oscTail κ w`.
* `TauCeti.differentiableAt_mellinContOscTop`, `TauCeti.mellinContOscTop_eq_integral`: holomorphy
  on `Re z < Re β_n` and agreement with the tail transform where `Re z < Re β_k` for `k ≤ n`.
* `TauCeti.exists_entire_mellinContOscTop`: the tail transform continues to an entire function,
  equal to `mellinContOscTop f κ p b β n` on `Re z < Re β_n` for every `n`.

## References

* [NIST DLMF], §2.5(ii), equations 2.5.18, 2.5.24 and 2.5.28.
* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, 1989, §III.2.

The contour rotation, the symmetry in `κ` and the continuation argument are adapted from
B. Braams, `lean-DLMF`, files `DLMFMathlib/Analysis/MellinOscillation.lean` and
`DLMF/AsymptoticApproximations/Mellin/Transforms.lean`.
-/

public noncomputable section

open Complex Filter Topology Asymptotics Set MeasureTheory Finset
open scoped Real ComplexConjugate

namespace TauCeti

/-- The model integral `∫₁^∞ u^{w-1} e^{iκu} du` for real `κ ≠ 0`, with the ray rotated to the
vertical through `1`: `i sgn(κ) e^{iκ} ∫₀^∞ (1 + i sgn(κ) y)^{w-1} e^{-|κ| y} dy`. It is entire
in `w` (`oscTail_spec`). -/
def oscTail (κ : ℝ) (w : ℂ) : ℂ :=
  I * Real.sign κ * cexp (κ * I) *
    ∫ y in Ioi (0 : ℝ), (1 + I * Real.sign κ * y) ^ (w - 1) * Real.exp (-|κ| * y)

/-- `y ↦ (1 + y)^M e^{-c y}` is integrable on `(0, ∞)` for `c > 0`. -/
private theorem integrableOn_one_add_rpow_mul_exp_neg (M : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => (1 + y) ^ M * Real.exp (-c * y)) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (half_pos hc)
    (((continuousOn_const.add continuousOn_id).rpow_const fun y (hy : 0 ≤ y) =>
      Or.inl (ne_of_gt (show (0 : ℝ) < 1 + y by linarith))).mul (by fun_prop)) ?_
  have h1 : (fun y : ℝ => (1 + y) ^ M) =O[atTop] fun y => Real.exp (c / 2 * (1 + y)) :=
    (isLittleO_rpow_exp_pos_mul_atTop M (half_pos hc)).isBigO.comp_tendsto
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  refine (h1.mul (isBigO_refl (fun y => Real.exp (-c * y)) atTop)).trans ?_
  refine IsBigO.of_bound (Real.exp (c / 2)) (Eventually.of_forall fun y => ?_)
  rw [← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- The base `1 + i sgn(κ) y` of the vertical-ray integrand has real part `1`. -/
private theorem re_one_add_I_mul_sign (κ y : ℝ) : (1 + I * Real.sign κ * y).re = 1 := by
  simp

/-- The vertical-ray integrand is bounded, locally uniformly in the exponent `w`, by an
integrable function of `y`. -/
private theorem norm_oscTail_integrand_le (κ : ℝ) {w₀ w : ℂ} (hw : ‖w - w₀‖ < 1)
    {y : ℝ} (hy : 0 < y) :
    ‖(1 + I * Real.sign κ * y) ^ (w - 1) * (Real.exp (-|κ| * y) : ℂ)‖ ≤
      Real.exp (π * (|w₀.im| + 1)) * ((1 + y) ^ (|w₀.re - 1| + 1) * Real.exp (-|κ| * y)) := by
  set z : ℂ := 1 + I * Real.sign κ * y
  have hs : |Real.sign κ| ≤ 1 := by
    rcases lt_trichotomy κ 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hz1 : 1 ≤ ‖z‖ := by
    have h := re_le_norm z
    rwa [show z.re = 1 from re_one_add_I_mul_sign κ y] at h
  have hzy : ‖z‖ ≤ 1 + y := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_one, norm_mul, norm_I, norm_real, Real.norm_eq_abs, one_mul, abs_of_pos hy]
    nlinarith
  have hre := (abs_re_le_norm (w - w₀)).trans hw.le
  have him := (abs_im_le_norm (w - w₀)).trans hw.le
  simp only [sub_re, sub_im] at hre him
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_cpow_le_mul_exp z (w - 1)).trans ?_)
    (Real.exp_pos _).le
  rw [mul_comm]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (by positivity) (by positivity)
  · simp only [sub_im, one_im, sub_zero]
    gcongr
    linarith [abs_sub_abs_le_abs_sub w.im w₀.im]
  · refine (Real.rpow_le_rpow_of_exponent_le hz1 ?_).trans
      (Real.rpow_le_rpow (by positivity) hzy (by positivity))
    simp only [sub_re, one_re]
    linarith [le_abs_self (w₀.re - 1), abs_le.1 hre]

/-- The vertical-ray integrand is integrable for every exponent. -/
private theorem integrableOn_oscTail_integrand {κ : ℝ} (hκ : κ ≠ 0) (w : ℂ) :
    IntegrableOn (fun y : ℝ => (1 + I * Real.sign κ * y) ^ (w - 1) * (Real.exp (-|κ| * y) : ℂ))
      (Ioi 0) := by
  refine (((integrableOn_one_add_rpow_mul_exp_neg (|w.re - 1| + 1) (abs_pos.2 hκ)).const_mul
    (Real.exp (π * (|w.im| + 1))))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun y _ => ?_) measurableSet_Ioi
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ (by fun_prop))
    exact (by fun_prop : ContinuousAt (fun y : ℝ => (1 : ℂ) + I * Real.sign κ * y) y).cpow
      continuousAt_const (Or.inl (by simp))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simpa using norm_oscTail_integrand_le κ (w₀ := w) (by simp) hy

/-- `oscTail κ` is entire. -/
private theorem differentiable_oscTail (κ : ℝ) : Differentiable ℂ (oscTail κ) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · have h0 : oscTail 0 = fun _ => 0 := funext fun w => by simp [oscTail]
    rw [h0]
    exact differentiable_const 0
  intro w₀
  refine DifferentiableAt.const_mul ?_ _
  refine (hasDerivAt_integral_of_dominated_of_differentiableOn (μ := volume.restrict (Ioi 0))
    Metric.isOpen_ball (Metric.mem_ball_self one_pos) (fun w _ => ?_) ?_
    ((integrableOn_one_add_rpow_mul_exp_neg (|w₀.re - 1| + 1) (abs_pos.2 hκ)).const_mul
      (Real.exp (π * (|w₀.im| + 1)))) ?_).differentiableAt
  · exact (integrableOn_oscTail_integrand hκ w).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy w hw
    exact norm_oscTail_integrand_le κ (by simpa [dist_eq_norm] using hw) hy
  · refine Eventually.of_forall fun y w _ => ?_
    have hz : (1 : ℂ) + I * Real.sign κ * y ≠ 0 := fun h => by
      simpa [re_one_add_I_mul_sign] using congrArg re h
    exact (((differentiableAt_id.sub_const 1).const_cpow (Or.inl hz)).mul_const
      _).differentiableWithinAt

/-- On `‖z‖ ≥ r > 0`, `‖z^{w-1} e^{iκz}‖ ≤ e^{π |Im w|} r^{Re w - 1} e^{-κ Im z}` when
`Re w ≤ 1`. -/
private theorem norm_cpow_mul_exp_le {κ : ℝ} {w : ℂ} (hw : w.re ≤ 1) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hrz : r ≤ ‖z‖) :
    ‖z ^ (w - 1) * cexp (κ * z * I)‖ ≤
      Real.exp (π * |w.im|) * r ^ (w.re - 1) * Real.exp (-κ * z.im) := by
  have hpow := norm_cpow_le_mul_exp z (w - 1)
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hpow
  have hexp : ((κ : ℂ) * z * I).re = -κ * z.im := by simp [mul_re, mul_im]
  rw [norm_mul, norm_exp, hexp]
  calc ‖z ^ (w - 1)‖ * Real.exp (-κ * z.im) ≤
        (‖z‖ ^ (w.re - 1) * Real.exp (π * |w.im|)) * Real.exp (-κ * z.im) := by
        gcongr
    _ ≤ (r ^ (w.re - 1) * Real.exp (π * |w.im|)) * Real.exp (-κ * z.im) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hr hrz (by linarith)) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = _ := by ring

/-- For `κ > 0` and `Re w < 1`, the integrals of `z^{w-1} e^{iκz}` over the top edge
`[1 + iR, R + iR]` and over the right edge `[R, R + iR]` of the rectangle tend to `0` as
`R → ∞`. -/
private theorem tendsto_integral_edges {κ : ℝ} (hκ : 0 < κ) {w : ℂ} (hw : w.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R,
      ((x : ℂ) + R * I) ^ (w - 1) * cexp (κ * ((x : ℂ) + R * I) * I)) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R,
      ((R : ℂ) + y * I) ^ (w - 1) * cexp (κ * ((R : ℂ) + y * I) * I)) atTop (𝓝 0) := by
  set C := Real.exp (π * |w.im|)
  refine ⟨?_, ?_⟩
  · have ht : Tendsto (fun R : ℝ => C * (R ^ w.re * Real.exp (-κ * R))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero w.re κ hκ).const_mul C
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 1) (b := R) (C := C * R ^ (w.re - 1) * Real.exp (-κ * R))
      (f := fun x : ℝ => ((x : ℂ) + R * I) ^ (w - 1) * cexp (κ * ((x : ℂ) + R * I) * I))
      fun x _ => by
        have h := norm_cpow_mul_exp_le (κ := κ) hw.le hR0 (z := (x : ℂ) + R * I)
          (by simpa using im_le_norm ((x : ℂ) + R * I))
        rwa [show ((x : ℂ) + R * I).im = R by simp] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hR)] at hb
    refine hb.trans ?_
    have he : R ^ w.re = R ^ (w.re - 1) * R := by
      rw [← Real.rpow_add_one hR0.ne']; congr 1; ring
    rw [he]
    nlinarith [mul_pos (mul_pos (Real.exp_pos (π * |w.im|)) (Real.rpow_pos_of_pos hR0 (w.re - 1)))
      (Real.exp_pos (-κ * R))]
  · have ht : Tendsto (fun R : ℝ => C * κ⁻¹ * R ^ (w.re - 1)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (y := 1 - w.re) (by linarith)).const_mul (C * κ⁻¹)
      simpa using h
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hR0.le
      (g := fun y : ℝ => C * R ^ (w.re - 1) * Real.exp (-κ * y))
      (f := fun y : ℝ => ((R : ℂ) + y * I) ^ (w - 1) * cexp (κ * ((R : ℂ) + y * I) * I))
      (Eventually.of_forall fun y _ => by
        have h := norm_cpow_mul_exp_le (κ := κ) hw.le hR0 (z := (R : ℂ) + y * I)
          (by simpa using re_le_norm ((R : ℂ) + y * I))
        rwa [show ((R : ℂ) + y * I).im = y by simp] at h)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have hexp : (∫ y in (0 : ℝ)..R, Real.exp (-κ * y)) ≤ κ⁻¹ := by
      rw [intervalIntegral.integral_of_le hR0.le]
      refine (setIntegral_mono_set (s := Ioc (0 : ℝ) R) (exp_neg_integrableOn_Ioi 0 hκ)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hy => hy.1)).trans (le_of_eq ?_)
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hκ) 0]
      simp
    rw [intervalIntegral.integral_const_mul] at hb
    refine hb.trans ?_
    calc C * R ^ (w.re - 1) * ∫ y in (0 : ℝ)..R, Real.exp (-κ * y) ≤
          C * R ^ (w.re - 1) * κ⁻¹ := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring

/-- For `κ > 0` and `Re w < 1`, rotating the ray `[1, ∞)` to the vertical through `1` shows that
`oscTail κ w` is the improper integral `lim_{T→∞} ∫₁^T u^{w-1} e^{iκu} du`. -/
private theorem tendsto_integral_oscTail_of_pos {κ : ℝ} (hκ : 0 < κ) {w : ℂ} (hw : w.re < 1) :
    Tendsto (fun T : ℝ => ∫ u in (1 : ℝ)..T, (u : ℂ) ^ (w - 1) * cexp (κ * u * I)) atTop
      (𝓝 (oscTail κ w)) := by
  let f : ℂ → ℂ := fun z => z ^ (w - 1) * cexp (κ * z * I)
  have htop : Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, f (x + R * I)) atTop (𝓝 0) :=
    (tendsto_integral_edges hκ hw).1
  have hright : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, f (R + y * I)) atTop (𝓝 0) :=
    (tendsto_integral_edges hκ hw).2
  have hleft (y : ℝ) : f (1 + y * I) =
      cexp (κ * I) * ((1 + I * Real.sign κ * y) ^ (w - 1) * Real.exp (-|κ| * y)) := by
    simp only [f, Real.sign_of_pos hκ, abs_of_pos hκ, ofReal_one, mul_one]
    have he : (κ : ℂ) * (1 + y * I) * I = κ * I + ((-κ * y : ℝ) : ℂ) := by
      push_cast; linear_combination (κ : ℂ) * y * I_sq
    rw [he, exp_add, ← ofReal_exp, show (1 : ℂ) + y * I = 1 + I * y by ring]
    ring
  have hleftlim : Tendsto (fun R : ℝ => I * ∫ y in (0 : ℝ)..R, f (1 + y * I)) atTop
      (𝓝 (oscTail κ w)) := by
    simp_rw [hleft, intervalIntegral.integral_const_mul]
    simpa only [oscTail, Real.sign_of_pos hκ, ofReal_one, mul_one, mul_assoc, abs_of_pos hκ,
      id_eq] using
      (intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_oscTail_integrand hκ.ne' w) tendsto_id).const_mul (I * cexp (κ * I))
  have heq (R : ℝ) (hR : 1 ≤ R) : (∫ u in (1 : ℝ)..R, f u) =
      (I * ∫ y in (0 : ℝ)..R, f (1 + y * I)) +
        (∫ x in (1 : ℝ)..R, f (x + R * I)) - I * ∫ y in (0 : ℝ)..R, f (R + y * I) := by
    have hd : DifferentiableOn ℂ f (re ⁻¹' Icc 1 R) := fun z hz =>
      (((hasDerivAt_id z).cpow_const (c := w - 1)
        (Or.inl (one_pos.trans_le hz.1))).differentiableAt.mul (by fun_prop)).differentiableWithinAt
    have hr := integral_boundary_rect_eq_zero_of_differentiableOn f (1 : ℂ) ((R : ℂ) + R * I)
      (hd.mono fun z hz => by
        simp only [mem_reProdIm, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero] at hz
        simpa only [Set.mem_preimage, uIcc_of_le hR] using hz.1)
    simp only [one_re, one_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add, zero_mul, ofReal_zero,
      ofReal_one, smul_eq_mul] at hr
    linear_combination hr
  have ht := (hleftlim.add htop).sub (hright.const_mul I)
  simp only [add_zero, mul_zero, sub_zero] at ht
  exact ht.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (heq R hR).symm)

/-- Reversing the sign of `κ` and conjugating the exponent conjugates `oscTail`. -/
theorem oscTail_neg_conj (κ : ℝ) (w : ℂ) : oscTail (-κ) (conj w) = conj (oscTail κ w) := by
  have hk (y : ℝ) : (1 + I * Real.sign (-κ) * y) ^ (conj w - 1) * (Real.exp (-|-κ| * y) : ℂ) =
      conj ((1 + I * Real.sign κ * y) ^ (w - 1) * (Real.exp (-|κ| * y) : ℂ)) := by
    have hslit : (1 : ℂ) + I * Real.sign κ * y ∈ slitPlane := Or.inl (by simp)
    have he : (1 : ℂ) + I * Real.sign (-κ) * y = conj (1 + I * Real.sign κ * y) := by
      simp only [Real.sign_neg, ofReal_neg, map_add, map_mul, map_one, conj_I, conj_ofReal]
      ring
    rw [he, conj_cpow _ _ (mem_slitPlane_iff_arg.mp hslit).1]
    simp only [map_sub, conj_conj, map_one, map_mul, conj_ofReal, abs_neg]
  have hphase : I * (Real.sign (-κ) : ℂ) * cexp ((-κ : ℝ) * I) =
      conj (I * Real.sign κ * cexp (κ * I)) := by
    simp only [Real.sign_neg, ofReal_neg, map_mul, conj_I, conj_ofReal, ← exp_conj]
    congr 1
    · ring
    · congr 1; ring
  unfold oscTail
  rw [map_mul, hphase, ← integral_conj]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun y _ => hk y)

/-- **The model oscillatory integral** (DLMF §2.5(ii)). For real `κ ≠ 0`, `oscTail κ` is entire
and is the improper integral `lim_{T→∞} ∫₁^T u^{w-1} e^{iκu} du` for `Re w < 1`. -/
theorem oscTail_spec {κ : ℝ} (hκ : κ ≠ 0) :
    Differentiable ℂ (oscTail κ) ∧ ∀ w : ℂ, w.re < 1 →
      Tendsto (fun T : ℝ => ∫ u in (1 : ℝ)..T, (u : ℂ) ^ (w - 1) * cexp (κ * u * I)) atTop
        (𝓝 (oscTail κ w)) := by
  refine ⟨differentiable_oscTail κ, fun w hw => ?_⟩
  rcases hκ.lt_or_gt with hneg | hpos
  · have hp := tendsto_integral_oscTail_of_pos (neg_pos.mpr hneg) (w := conj w) (by simpa using hw)
    have ht := continuous_conj.continuousAt.tendsto.comp hp
    rw [oscTail_neg_conj, conj_conj] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simp only [Function.comp_apply, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hT] at hu
    have harg : (u : ℂ).arg ≠ π := by
      rw [arg_ofReal_of_nonneg (one_pos.trans_le hu.1).le]; exact Real.pi_pos.ne
    have hpow : conj ((u : ℂ) ^ (conj w - 1)) = (u : ℂ) ^ (w - 1) := by
      simpa only [map_sub, map_one, conj_ofReal] using (conj_cpow (u : ℂ) (w - 1) harg).symm
    simp only [map_mul, hpow, ← exp_conj, map_neg, conj_ofReal, conj_I, ofReal_neg]
    ring_nf
  · exact tendsto_integral_oscTail_of_pos hpos hw

/-- `oscTail κ 1 = i e^{iκ}/κ`, while `∫₁^T e^{iκu} du` has no limit as `T → ∞`. -/
theorem oscTail_one (κ : ℝ) : oscTail κ 1 = I * cexp (κ * I) / κ := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp [oscTail]
  have hi : (∫ y in Ioi (0 : ℝ), (1 + I * Real.sign κ * y) ^ ((1 : ℂ) - 1) *
      (Real.exp (-|κ| * y) : ℂ)) = ((|κ| : ℝ) : ℂ)⁻¹ := by
    simp only [sub_self, cpow_zero, one_mul]
    rw [integral_complex_ofReal, integral_exp_mul_Ioi (neg_neg_of_pos (abs_pos.mpr hκ)) 0]
    simp
  have hs : (Real.sign κ : ℂ) * κ = ((|κ| : ℝ) : ℂ) := by
    rcases hκ.lt_or_gt with h | h
    · simp [Real.sign_of_neg h, abs_of_neg h]
    · simp [Real.sign_of_pos h, abs_of_pos h]
  rw [oscTail, hi]
  have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ
  have hac : ((|κ| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr hκ).ne'
  field_simp
  exact hs

/-- For `Re w < 0`, `u ↦ u^{w-1} e^{iκu}` is integrable on `(1, ∞)`. -/
private theorem integrableOn_cpow_mul_exp_mul_I {w : ℂ} (hw : w.re < 0) (κ : ℝ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (w - 1) * cexp (κ * u * I)) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := w.re - 1) (by linarith) one_pos).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    exact ContinuousAt.continuousWithinAt ((continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.2 (one_pos.trans hu))).mul (by fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (one_pos.trans hu), ← ofReal_mul,
      norm_exp_ofReal_mul_I]
    simp

/-- For `Re w < 0` the model integral converges absolutely and equals `oscTail κ w`. -/
theorem oscTail_eq_integral {κ : ℝ} (hκ : κ ≠ 0) {w : ℂ} (hw : w.re < 0) :
    oscTail κ w = ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (w - 1) * cexp (κ * u * I) :=
  tendsto_nhds_unique ((oscTail_spec hκ).2 w (by linarith))
    (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_cpow_mul_exp_mul_I hw κ) tendsto_id)

/-- For `Re z < Re β`, `t ↦ t^{z-1} e^{iκt^p} t^{-β}` is integrable on `(1, ∞)`. -/
private theorem integrableOn_cpow_mul_exp_rpow_mul_cpow (κ p : ℝ) {z β : ℂ} (hz : z.re < β.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) *
      (cexp (((κ * t ^ p : ℝ) : ℂ) * I) * (t : ℂ) ^ (-β))) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := z.re - 1 - β.re) (by linarith) one_pos).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (one_pos.trans ht)
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuous_ofReal.continuousAt.cpow continuousAt_const ht0).mul (ContinuousAt.mul ?_
      (continuous_ofReal.continuousAt.cpow continuousAt_const ht0))
    exact (continuous_exp.comp (continuous_ofReal.mul continuous_const)).continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl (one_pos.trans ht).ne')))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := one_pos.trans ht
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_cpow_eq_rpow_re_of_pos ht0,
      norm_cpow_eq_rpow_re_of_pos ht0, one_mul, ← Real.rpow_add ht0]
    simp only [sub_re, one_re, neg_re]
    exact le_of_eq (by ring_nf)

/-- One oscillatory model term: for `p > 0` and `Re z < Re β`, the substitution `u = t^p` turns
`∫₁^∞ t^{z-1} e^{iκt^p} t^{-β} dt` into `p⁻¹ oscTail κ ((z - β)/p)`. -/
private theorem integral_cpow_mul_exp_rpow_mul_cpow {κ p : ℝ} (hκ : κ ≠ 0) (hp : 0 < p)
    {z β : ℂ} (hz : z.re < β.re) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * (cexp (((κ * t ^ p : ℝ) : ℂ) * I) * (t : ℂ) ^ (-β)) =
      (p : ℂ)⁻¹ * oscTail κ ((z - β) / p) := by
  set w : ℂ := (z - β) / p
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have hw : w.re < 0 := by
    simp only [w, div_ofReal_re, sub_re]; exact div_neg_of_neg_of_pos (by linarith) hp
  have hI (g : ℝ → ℂ) :
      ∫ x in Ioi (1 : ℝ), g x = ∫ x in Ioi (0 : ℝ), (Set.Ioi 1).indicator g x := by
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_of_le_right zero_le_one]
  rw [oscTail_eq_integral hκ hw, hI, hI]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos hp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have hiff : 1 < t ^ p ↔ 1 < t := by
    rw [Real.one_lt_rpow_iff_of_pos ht]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith [h.2]
    · exact fun h => Or.inl ⟨h, hp⟩
  by_cases h1 : 1 < t
  · have hmem : t ^ p ∈ Ioi (1 : ℝ) := hiff.2 h1
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    rw [indicator_of_mem (show t ∈ Ioi (1 : ℝ) from h1), indicator_of_mem hmem, real_smul,
      ← cpow_mul_ofReal_nonneg ht.le,
      show ((p * t ^ (p - 1) : ℝ) : ℂ) = p * (t : ℂ) ^ ((p - 1 : ℝ) : ℂ) by
        rw [ofReal_mul, ofReal_cpow ht.le], mul_assoc (p : ℂ), inv_mul_cancel_left₀ hp0]
    have hpow : (t : ℂ) ^ ((p - 1 : ℝ) : ℂ) * (t : ℂ) ^ ((p : ℂ) * (w - 1)) =
        (t : ℂ) ^ (z - 1) * (t : ℂ) ^ (-β) := by
      rw [← cpow_add _ _ htc, ← cpow_add _ _ htc]
      congr 1
      simp only [w]
      push_cast
      field_simp
      ring
    have hc : cexp (κ * ((t ^ p : ℝ) : ℂ) * I) = cexp (((κ * t ^ p : ℝ) : ℂ) * I) := by
      push_cast; ring_nf
    rw [hc]
    linear_combination (-cexp (((κ * t ^ p : ℝ) : ℂ) * I)) * hpow
  · rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from h1),
      indicator_of_notMem (show t ^ p ∉ Ioi (1 : ℝ) from mt hiff.1 h1)]
    simp

/-- The tail Mellin transform `∫₁^∞ t^{z-1} f(t) dt` of `f` with an oscillatory expansion
`f(t) ~ e^{iκt^p} ∑ b_k t^{-β_k}` at `+∞` (DLMF 2.5.18, `κ ≠ 0`), continued through `n` terms of
the expansion; it is holomorphic on `Re z < Re β_n` (`differentiableAt_mellinContOscTop`). -/
def mellinContOscTop (f : ℝ → ℂ) (κ p : ℝ) (b β : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) *
      (f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) * ∑ k ∈ range n, b k * (t : ℂ) ^ (-β k))) +
    (p : ℂ)⁻¹ * ∑ k ∈ range n, b k * oscTail κ ((z - β k) / p)

/-- The oscillatory model sum `e^{iκt^p} ∑_{k<n} b_k t^{-β_k}` is continuous on `[1, ∞)`. -/
private theorem continuousOn_oscModel (κ p : ℝ) (b β : ℕ → ℂ) (n : ℕ) :
    ContinuousOn (fun t : ℝ => cexp (((κ * t ^ p : ℝ) : ℂ) * I) *
      ∑ k ∈ range n, b k * (t : ℂ) ^ (-β k)) (Ici 1) := by
  refine ContinuousOn.mul (fun t ht => ?_) (continuousOn_finsetSum _ fun k _ t ht => ?_)
  · exact ((continuous_exp.comp (continuous_ofReal.mul continuous_const)).continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
        (Or.inl (one_pos.trans_le ht).ne')))).continuousWithinAt
  · exact (continuousAt_const.mul (continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.2 (one_pos.trans_le ht)))).continuousWithinAt

/-- If `g` is locally integrable on `[1, ∞)` and `O(t^{-a})` at `+∞`, then
`t ↦ t^{z-1} g(t)` is integrable on `(1, ∞)` for `Re z < a`. -/
private theorem integrableOn_cpow_mul_of_isBigO {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ici 1))
    {a : ℝ} (hO : g =O[atTop] fun t => t ^ (-a)) {z : ℂ} (hz : z.re < a) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * g t) (Ioi 1) := by
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Ici 1) := fun t ht =>
    (continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.2 (one_pos.trans_le ht))).continuousWithinAt
  have hloc : LocallyIntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * g t) (Ici 1) :=
    hg.continuousOn_mul hc isClosed_Ici.isLocallyClosed
  have hpow : (fun t : ℝ => (t : ℂ) ^ (z - 1)) =O[atTop] fun t => t ^ (z.re - 1) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_cpow_eq_rpow_re_of_pos ht, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    simp
  have ho : (fun t : ℝ => (t : ℂ) ^ (z - 1) * g t) =O[atTop] fun t => t ^ (z.re - 1 - a) := by
    refine (hpow.mul hO).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← Real.rpow_add ht]; ring_nf
  exact (LocallyIntegrableOn.integrableOn_of_isBigO_atTop hloc ho
    (integrableAtFilter_rpow_atTop_iff.2 (by linarith))).mono_set Ioi_subset_Ici_self

/-- **Holomorphy of the continued tail transform.** If `f` is locally integrable on `[1, ∞)` and
`f(t) - e^{iκt^p} ∑_{k<n} b_k t^{-β_k} = O(t^{-Re β_n})`, then `mellinContOscTop f κ p b β n` is
holomorphic at every `z` with `Re z < Re β_n`. -/
theorem differentiableAt_mellinContOscTop {f : ℝ → ℂ} {κ p : ℝ} {b β : ℕ → ℂ} {n : ℕ}
    (hexp : (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) *
      ∑ k ∈ range n, b k * (t : ℂ) ^ (-β k)) =O[atTop] fun t => t ^ (-(β n).re))
    {z : ℂ} (hz : z.re < (β n).re) :
    DifferentiableAt ℂ (mellinContOscTop f κ p b β n) z := by
  set r : ℝ → ℂ := fun t => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) *
    ∑ k ∈ range n, b k * (t : ℂ) ^ (-β k)
  have hd := differentiableOn_integral_mul_cpow_of_isBigO one_pos hexp
  have hint : DifferentiableAt ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * r t) z := by
    have hs : -z ∈ {s : ℂ | -(β n).re < s.re} := show -(β n).re < (-z).re by
      rw [neg_re]; linarith
    have h := ((hd (-z) hs).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds hs)).comp z differentiableAt_id.neg
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [r]
    rw [mul_comm, show -(-v + 1) = v - 1 by ring]
  refine hint.add (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ =>
    (((differentiable_oscTail κ) _).comp z
      ((differentiableAt_id.sub_const _).div_const _)).const_mul _) _)

/-- **Agreement with the tail transform.** Under the hypotheses of
`exists_entire_mellinContOscTop`, `mellinContOscTop f κ p b β n z = ∫₁^∞ t^{z-1} f(t) dt`
when `Re z < Re β_k` for all `k ≤ n`, and the integral converges absolutely there. -/
theorem mellinContOscTop_eq_integral {f : ℝ → ℂ} {κ p : ℝ} {b β : ℕ → ℂ} (hκ : κ ≠ 0)
    (hp : 0 < p) (hf : LocallyIntegrableOn f (Ici 1))
    (hexp : ∀ N, (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) *
      ∑ k ∈ range N, b k * (t : ℂ) ^ (-β k)) =O[atTop] fun t => t ^ (-(β N).re))
    (n : ℕ) {z : ℂ} (hz : ∀ k ≤ n, z.re < (β k).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * f t) (Ioi 1) ∧
      mellinContOscTop f κ p b β n z = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * f t := by
  have hloc (N : ℕ) : LocallyIntegrableOn (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) *
      ∑ k ∈ range N, b k * (t : ℂ) ^ (-β k)) (Ici 1) :=
    hf.sub ((continuousOn_oscModel κ p b β N).locallyIntegrableOn measurableSet_Ici)
  have hrem := integrableOn_cpow_mul_of_isBigO (hloc n) (hexp n) (hz n le_rfl)
  have hzk (k : ℕ) (hk : k ∈ range n) : z.re < (β k).re := hz k (mem_range.1 hk).le
  have hmod (k : ℕ) (hk : k ∈ range n) := integrableOn_cpow_mul_exp_rpow_mul_cpow κ p (hzk k hk)
  have hf0 := integrableOn_cpow_mul_of_isBigO (hloc 0) (hexp 0) (hz 0 n.zero_le)
  simp only [range_zero, sum_empty, mul_zero, sub_zero] at hf0
  refine ⟨hf0, ?_⟩
  have hsplit : ∀ t : ℝ, (t : ℂ) ^ (z - 1) * f t = (t : ℂ) ^ (z - 1) *
      (f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) * ∑ k ∈ range n, b k * (t : ℂ) ^ (-β k)) +
      ∑ k ∈ range n, b k * ((t : ℂ) ^ (z - 1) *
        (cexp (((κ * t ^ p : ℝ) : ℂ) * I) * (t : ℂ) ^ (-β k))) := fun t => by
    have hs : ∑ k ∈ range n, b k * ((t : ℂ) ^ (z - 1) *
        (cexp (((κ * t ^ p : ℝ) : ℂ) * I) * (t : ℂ) ^ (-β k))) = (t : ℂ) ^ (z - 1) *
        (cexp (((κ * t ^ p : ℝ) : ℂ) * I) * ∑ k ∈ range n, b k * (t : ℂ) ^ (-β k)) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [hs]; ring
  simp_rw [hsplit]
  rw [integral_add hrem (integrable_finsetSum _ fun k _ => (hmod k ‹_›).const_mul _),
    integral_finsetSum _ fun k hk => (hmod k hk).const_mul _, mellinContOscTop, mul_sum]
  congr 1
  exact sum_congr rfl fun k hk => by
    rw [integral_const_mul, integral_cpow_mul_exp_rpow_mul_cpow hκ hp (hzk k hk)]; ring

/-- **Entire continuation of an oscillatory tail transform** (DLMF §2.5(ii), 2.5.18 with
`κ ≠ 0`). If `f` is locally integrable on `[1, ∞)` and
`f(t) - e^{iκt^p} ∑_{k<n} b_k t^{-β_k} = O(t^{-Re β_n})` as `t → ∞` for every `n`, with `p > 0`
and `Re β_k → ∞` (monotonicity is not needed), then the tail Mellin transform
`∫₁^∞ t^{z-1} f(t) dt`, defined for `Re z < Re β₀`, continues to an entire function, which
equals `mellinContOscTop f κ p b β n` on `Re z < Re β_n` for every `n`. -/
theorem exists_entire_mellinContOscTop {f : ℝ → ℂ} {κ p : ℝ} {b β : ℕ → ℂ} (hκ : κ ≠ 0)
    (hp : 0 < p) (hf : LocallyIntegrableOn f (Ici 1))
    (hβtop : Tendsto (fun k => (β k).re) atTop atTop)
    (hexp : ∀ N, (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) *
      ∑ k ∈ range N, b k * (t : ℂ) ^ (-β k)) =O[atTop] fun t => t ^ (-(β N).re)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ n, EqOn F (mellinContOscTop f κ p b β n) {z | z.re < (β n).re}) ∧
      ∀ z : ℂ, z.re < (β 0).re → F z = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * f t := by
  set A := mellinContOscTop f κ p b β
  have hAd (n : ℕ) {z : ℂ} (hz : z.re < (β n).re) : DifferentiableAt ℂ (A n) z :=
    differentiableAt_mellinContOscTop (hexp n) hz
  have hAe (n : ℕ) {z : ℂ} (hz : ∀ k ≤ n, z.re < (β k).re) :
      A n z = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * f t :=
    (mellinContOscTop_eq_integral hκ hp hf hexp n hz).2
  have hAA (n m : ℕ) {z : ℂ} (hn : z.re < (β n).re) (hm : z.re < (β m).re) : A n z = A m z := by
    set U : Set ℂ := {z | z.re < min (β n).re (β m).re}
    have hopen : IsOpen U := isOpen_lt continuous_re continuous_const
    have han (k : ℕ) (hk : ∀ v ∈ U, v.re < (β k).re) : AnalyticOnNhd ℂ (A k) U :=
      (show DifferentiableOn ℂ (A k) U from fun v hv =>
        (hAd k (hk v hv)).differentiableWithinAt).analyticOnNhd hopen
    obtain ⟨c, hc⟩ := ((range (max n m + 1)).image fun k => (β k).re).bddBelow
    have hwk (v : ℂ) (hv : v.re < c) (N : ℕ) (hN : N ≤ max n m) : ∀ k ≤ N, v.re < (β k).re :=
      fun k hk => hv.trans_le (hc (mem_image_of_mem _ (mem_range.2 (by omega))))
    set w : ℂ := ((c - 1 : ℝ) : ℂ)
    have hw0 : w.re < c := by simp [w]
    have he : A n =ᶠ[𝓝 w] A m := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hw0] with v hv
      rw [hAe n (hwk v hv n (le_max_left _ _)), hAe m (hwk v hv m (le_max_right _ _))]
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (han n fun v hv => hv.trans_le (min_le_left _ _))
      (han m fun v hv => hv.trans_le (min_le_right _ _)) (convex_halfSpace_re_lt _).isPreconnected
      (lt_min (hwk w hw0 n (le_max_left _ _) n le_rfl) (hwk w hw0 m (le_max_right _ _) m le_rfl))
      he (lt_min hn hm)
  have hex (z : ℂ) : ∃ n, z.re < (β n).re := (hβtop.eventually_gt_atTop z.re).exists
  classical
  have key (z : ℂ) (n : ℕ) (hn : z.re < (β n).re) : A (Nat.find (hex z)) z = A n z :=
    hAA _ n (Nat.find_spec (hex z)) hn
  refine ⟨fun z => A (Nat.find (hex z)) z, fun z => ?_, fun n z hz => key z n hz,
    fun z hz => (key z 0 hz).trans (hAe 0 fun k hk => by rwa [Nat.le_zero.1 hk])⟩
  have hz := Nat.find_spec (hex z)
  refine (hAd _ hz).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hz] with v hv
  exact key v _ hv

end TauCeti
