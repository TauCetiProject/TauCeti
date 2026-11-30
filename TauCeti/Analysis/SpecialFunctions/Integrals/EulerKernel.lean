/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Euler-kernel substitution and interval integrability

Interval integrability, domination estimates, and the rational substitution
`w = (1 - x) s / (x + (1 - x) s)` on `[0, 1]` for real Euler-type kernels
`(1 - s)^(b - 1) s^(a - 1) (x + (1 - x) s)^c`, shared between the Euler integral representation
of real digamma and the zero-balanced hypergeometric connection formula.

## Main declarations

* `TauCeti.one_sub_rpow_mul_integral_rpow_mul_add_mul_rpow`: the substitution
  `w = (1 - x) s / (x + (1 - x) s)` relating the totalized interval integrals
  `(1 - x)^a ∫₀¹ s^(a-1) (x + (1-x) s)^(-a)` and `∫₀^(1-x) w^(a-1) / (1 - w)` for all `a : ℝ`
  and `x ∈ (0, 1)` (with integrable kernels when `0 < a`).
* `TauCeti.intervalIntegrable_rpow_mul_add_mul_rpow`,
  `TauCeti.intervalIntegrable_one_sub_rpow_mul_rpow_mul_add_mul_rpow`, and
  `TauCeti.intervalIntegrable_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow`: interval
  integrability on `[0, 1]` of the singular and regularized Euler kernels.
* `Real.intervalIntegrable_rpow_sub_one_div_one_sub`: interval integrability of the Euler
  digamma kernel `(w ^ (a - 1) - 1) / (1 - w)` on `[0, 1]` for `0 < a`.
* `Real.one_sub_rpow_mul_integral_rpow_mul_add_mul_rpow_eq_sub_log`: for `0 < a` and
  `x ∈ (0, 1)`, rewriting `(1 - x) ^ a * ∫ s in 0..1, s^(a-1) (x + (1-x) s)^(-a)` as
  `(∫ w in 0..(1-x), (w^(a-1) - 1) / (1 - w)) - log x`.
* `Real.abs_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow_le`: uniform domination bound for
  the regularized Euler kernel on `(0, 1)` when `0 < a ≤ 1`.
* `Real.tendsto_integral_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow`: the regularized
  Euler-kernel limit as `x → 0⁺` for `0 < a ≤ 1`.
-/

public section

namespace TauCeti

private theorem add_one_sub_mul_pos {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < x + (1 - x) * s := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · simpa using hx
  · have hsum : x + (1 - x) * s = s + x * (1 - s) := by ring
    rw [hsum]
    linarith [mul_nonneg hx.le (sub_nonneg.mpr hs.2)]

private theorem continuousOn_add_one_sub_mul_rpow {x : ℝ} (hx : 0 < x) (c : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (x + (1 - x) * s) ^ c) (Set.Icc 0 1) :=
  ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (add_one_sub_mul_pos hx hs).ne'

/-- For every `a : ℝ` and `x ∈ (0, 1)`, substituting `w = (1 - x) s / (x + (1 - x) s)` on `[0, 1]`
equates the totalized interval integrals
`(1 - x) ^ a * ∫ s in (0 : ℝ)..1, s ^ (a - 1) * (x + (1 - x) * s) ^ (-a) =`
`∫ w in (0 : ℝ)..(1 - x), w ^ (a - 1) / (1 - w)`. For `0 < a`, both integrands are interval
integrable (see `TauCeti.intervalIntegrable_rpow_mul_add_mul_rpow`).
-/
theorem one_sub_rpow_mul_integral_rpow_mul_add_mul_rpow {a x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - x) ^ a * (∫ s in (0 : ℝ)..1, s ^ (a - 1) * (x + (1 - x) * s) ^ (-a)) =
      ∫ w in (0 : ℝ)..(1 - x), w ^ (a - 1) / (1 - w) := by
  let u : ℝ → ℝ := fun s ↦ (1 - x) * s / (x + (1 - x) * s)
  let u' : ℝ → ℝ := fun s ↦ x * (1 - x) / (x + (1 - x) * s) ^ 2
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := u) (f' := u') (a := (0 : ℝ)) (b := 1)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact (add_one_sub_mul_pos hx.1 hs).ne')
    (fun s hs ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
      exact (((hasDerivAt_id s).const_mul (1 - x)).div
        (((hasDerivAt_id s).const_mul (1 - x)).const_add x)
        (add_one_sub_mul_pos hx.1 (Set.Ioo_subset_Icc_self hs)).ne').congr_deriv
        (by dsimp [u']; ring))
    (fun _ _ ↦ div_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) (sq_nonneg _))
    (g := fun w : ℝ ↦ w ^ (a - 1) / (1 - w))
  rw [(by simp [u] : u 0 = 0),
    (by dsimp [u]; rw [mul_one, add_sub_cancel, div_one] : u 1 = 1 - x)] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at hs
  have h1x := sub_pos.mpr hx.2
  have hD := add_one_sub_mul_pos hx.1 ⟨hs.1.le, hs.2⟩
  have h1u : 1 - (1 - x) * s / (x + (1 - x) * s) = x / (x + (1 - x) * s) := by
    field_simp [hD.ne']; ring
  have h1xa : (1 - x) ^ a = (1 - x) ^ (a - 1) * (1 - x) := by
    simpa only [sub_add_cancel] using Real.rpow_add_one h1x.ne' (a - 1)
  have hDa : (x + (1 - x) * s) ^ a = (x + (1 - x) * s) ^ (a - 1) * (x + (1 - x) * s) := by
    simpa only [sub_add_cancel] using Real.rpow_add_one hD.ne' (a - 1)
  dsimp [u, u']
  rw [Real.div_rpow (mul_nonneg h1x.le hs.1.le) hD.le, Real.mul_rpow h1x.le hs.1.le, h1u,
    h1xa, Real.rpow_neg hD.le, hDa]
  field_simp [hx.1.ne', hD.ne', (Real.rpow_pos_of_pos hD (a - 1)).ne']

/-- Interval integrability on `[0, 1]` of the half-singular Euler kernel
`s ^ (a - 1) * (x + (1 - x) * s) ^ c` for `0 < a` and `0 < x`. -/
theorem intervalIntegrable_rpow_mul_add_mul_rpow {a x : ℝ} (ha : 0 < a) (hx₀ : 0 < x) (c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ (a - 1) * (x + (1 - x) * s) ^ c)
      MeasureTheory.volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn <| by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_add_one_sub_mul_rpow hx₀ c

/-- Interval integrability on `[0, 1]` of the beta-weighted Euler kernel
`(1 - s) ^ (b - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ c` for `0 < a`, `0 < b`, and
`0 < x`. -/
theorem intervalIntegrable_one_sub_rpow_mul_rpow_mul_add_mul_rpow {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₀ : 0 < x) (c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (b - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ c)
      MeasureTheory.volume 0 1 :=
  ((intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩).mul_continuousOn <| by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_add_one_sub_mul_rpow hx₀ c).congr fun _ _ ↦ by ring

/-- Interval integrability on `[0, 1]` of the regularized Euler kernel
`((1 - s) ^ (b - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ c` for `0 < a`, `0 < b`, and
`0 < x`. -/
theorem intervalIntegrable_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₀ : 0 < x) (c : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ ((1 - s) ^ (b - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ c)
      MeasureTheory.volume 0 1 :=
  ((intervalIntegrable_one_sub_rpow_mul_rpow_mul_add_mul_rpow ha hb hx₀ c).sub
    (intervalIntegrable_rpow_mul_add_mul_rpow ha hx₀ c)).congr fun _ _ ↦ by ring

end TauCeti

namespace Real

open Filter MeasureTheory Set

/-- For every `0 < a`, the Euler digamma kernel `(w ^ (a - 1) - 1) / (1 - w)` is interval
integrable on `[0, 1]`. -/
theorem intervalIntegrable_rpow_sub_one_div_one_sub {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun w : ℝ ↦ (w ^ (a - 1) - 1) / (1 - w)) volume 0 1 := by
  have hdom : IntervalIntegrable (fun w : ℝ ↦ w ^ (a - 1) + (⌈a⌉₊ : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).add intervalIntegrable_const
  rw [intervalIntegrable_iff, IntegrableOn, uIoc_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hdom ⊢
  refine hdom.mono' ((((ContinuousOn.rpow_const (s := Ioo (0 : ℝ) 1) continuousOn_id
    fun w hw ↦ Or.inl hw.1.ne').sub continuousOn_const).div (continuousOn_const.sub continuousOn_id)
      fun w hw ↦ sub_ne_zero.mpr hw.2.ne').aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  simpa only [Real.norm_eq_abs] using Real.abs_rpow_sub_one_div_one_sub_le ha hw.1 hw.2

/-- Splitting the singular Euler-type integral on `[0, 1]` for `0 < a` and `x ∈ (0, 1)` into
the truncated Euler digamma kernel on `[0, 1 - x]` minus `log x`:
`(1 - x) ^ a * ∫ s in (0 : ℝ)..1, s ^ (a - 1) * (x + (1 - x) * s) ^ (-a) =`
`(∫ w in (0 : ℝ)..(1 - x), (w ^ (a - 1) - 1) / (1 - w)) - Real.log x`. -/
theorem one_sub_rpow_mul_integral_rpow_mul_add_mul_rpow_eq_sub_log {a x : ℝ}
    (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - x) ^ a * (∫ s in (0 : ℝ)..1, s ^ (a - 1) * (x + (1 - x) * s) ^ (-a)) =
      (∫ w in (0 : ℝ)..(1 - x), (w ^ (a - 1) - 1) / (1 - w)) - Real.log x := by
  have hint1 : IntervalIntegrable (fun w ↦ (w ^ (a - 1) - 1) / (1 - w)) volume 0 (1 - x) :=
    (Real.intervalIntegrable_rpow_sub_one_div_one_sub ha).mono_set <| by
      rw [uIcc_of_le (sub_nonneg.mpr hx.2.le), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by linarith [hx.1])
  have hint2 : IntervalIntegrable (fun w : ℝ ↦ (1 - w)⁻¹) volume 0 (1 - x) :=
    (ContinuousOn.inv₀ (by fun_prop) fun w hw ↦ by
      rw [uIcc_of_le (sub_nonneg.mpr hx.2.le)] at hw; linarith [hw.2, hx.1]).intervalIntegrable
  have hlog : ∫ w in (0 : ℝ)..(1 - x), (1 - w)⁻¹ = -Real.log x := by
    have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) 1 (a := 0) (b := 1 - x)
    simp only [sub_sub_cancel, sub_zero] at h
    rw [h, integral_inv_of_pos hx.1 zero_lt_one, one_div, Real.log_inv]
  rw [TauCeti.one_sub_rpow_mul_integral_rpow_mul_add_mul_rpow hx,
    intervalIntegral.integral_congr (fun _ _ ↦ by ring :
      ∀ w ∈ uIcc 0 (1 - x), w ^ (a - 1) / (1 - w) = (w ^ (a - 1) - 1) / (1 - w) + (1 - w)⁻¹),
    intervalIntegral.integral_add hint1 hint2, hlog, ← sub_eq_add_neg]

/-- Uniform domination bound for the regularized Euler kernel on `(0, 1)`: for `0 < a ≤ 1`,
`0 ≤ x`, and `0 < s < 1`,
`|((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a)| ≤ (1 - s) ^ (a - 1)`. -/
theorem abs_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow_le {a x s : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hx₀ : 0 ≤ x) (hs₀ : 0 < s) (hs₁ : s < 1) :
    |((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a)| ≤
      (1 - s) ^ (a - 1) := by
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs₁
  have h1s_nn : 0 ≤ (1 - s) ^ (a - 1) - 1 := sub_nonneg.mpr <| by
    simpa using rpow_le_rpow_of_exponent_ge h1s_pos (by linarith) (by linarith : a - 1 ≤ 0)
  have hdiv_le : ((1 - s) ^ (a - 1) - 1) / s ≤ (1 - s) ^ (a - 1) := by
    simpa only [sub_sub_cancel] using (le_abs_self _).trans
      (abs_rpow_sub_one_div_one_sub_le_of_le_one ha₀ ha₁ h1s_pos (by linarith))
  have hD_ge : s ≤ x + (1 - x) * s := by nlinarith
  have hD_rpow : (x + (1 - x) * s) ^ (-a) ≤ s ^ (-a) :=
    rpow_le_rpow_of_nonpos hs₀ hD_ge (by linarith)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg h1s_nn (rpow_nonneg hs₀.le _))
    (rpow_nonneg (hs₀.le.trans hD_ge) _))]
  have hs_comb : s ^ (a - 1) * s ^ (-a) = s⁻¹ := by
    rw [← rpow_add hs₀, (by ring : a - 1 + -a = -1), rpow_neg_one]
  exact ((mul_le_mul_of_nonneg_left hD_rpow (mul_nonneg h1s_nn (rpow_nonneg hs₀.le _))).trans_eq
    (by rw [div_eq_mul_inv, ← hs_comb]; ring :
      _ = ((1 - s) ^ (a - 1) - 1) / s)).trans hdiv_le

open scoped Topology in
/-- Regularized Euler-kernel limit: for `0 < a ≤ 1`, as `x → 0⁺`,
`∫ s in (0 : ℝ)..1, ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a)`
converges to `∫ w in (0 : ℝ)..1, (w ^ (a - 1) - 1) / (1 - w)`. -/
theorem tendsto_integral_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) :
    Tendsto (fun x ↦ ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a))
      (𝓝[>] 0) (𝓝 (∫ w in (0 : ℝ)..1, (w ^ (a - 1) - 1) / (1 - w))) := by
  have hb_int : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (a - 1)) volume 0 1 := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < a - 1)).comp_sub_left 1).symm
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ))
    (F := fun x s ↦ ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a))
    (f := fun s ↦ ((1 - s) ^ (a - 1) - 1) / s) (fun s ↦ (1 - s) ^ (a - 1)) ?_ ?_ hb_int ?_
  · have h := intervalIntegral.integral_comp_sub_left
      (fun w ↦ (w ^ (a - 1) - 1) / (1 - w)) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    rwa [h] at hdct
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact (intervalIntegrable_iff.mp
      (TauCeti.intervalIntegrable_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow
        ha₀ ha₀ hx.1 (-a))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs1 hs
    rw [uIoc_of_le zero_le_one] at hs
    simpa only [Real.norm_eq_abs] using
      abs_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow_le ha₀ ha₁ hx.1.le
        hs.1 (lt_of_le_of_ne hs.2 hs1)
  · refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hlim : Tendsto
        (fun x : ℝ ↦ ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a))
        (𝓝[>] 0) (𝓝 (((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (0 + (1 - 0) * s) ^ (-a))) :=
      ((continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop)
        (Or.inl (by simp [hs.1.ne'])))).continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    rwa [(by rw [zero_add, sub_zero, one_mul, mul_assoc, ← rpow_add hs.1,
        (by ring : a - 1 + -a = -1), rpow_neg_one, div_eq_mul_inv] :
      ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (0 + (1 - 0) * s) ^ (-a) =
        ((1 - s) ^ (a - 1) - 1) / s)] at hlim

end Real
