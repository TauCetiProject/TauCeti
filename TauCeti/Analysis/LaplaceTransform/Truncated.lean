/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Analytic.ExponentialIntegral
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Truncated Laplace transforms of bounded functions

For `f : ℝ → ℂ`, this file studies the Laplace transform `G z = ∫ t in Ici 0, f t * exp (-z t)`
and its truncations `G_T z = ∫ t in 0..T, f t * exp (-z t)`:

* each truncation is entire, also for `f` with values in a complex normed space
  (`differentiable_intervalIntegral_cexp_neg_mul_smul`,
  `differentiable_intervalIntegral_mul_cexp_neg_mul`), with derivative the truncation of
  `t ↦ -t • f t` when `f` is interval integrable
  (`hasDerivAt_intervalIntegral_cexp_neg_mul_smul`), and `n`-th derivative the truncation of
  `t ↦ (-t) ^ n • f t` (`iteratedDeriv_intervalIntegral_cexp_neg_mul_smul`), with the bound
  `‖G_T z‖ ≤ exp (T * max 0 (-re z)) * ∫ t in 0..T, ‖f t‖` for `0 ≤ T`
  (`norm_intervalIntegral_cexp_neg_mul_smul_le`), and, for `f` bounded on `[0, ∞)`, the full
  transform is holomorphic on `0 < re z` (`differentiableOn_integral_mul_cexp_neg_mul`);
* if `‖f‖ ≤ M` on `[0, ∞)`, the tail bound `‖G z - G_T z‖ ≤ M exp (-T re z) / re z` holds for
  `0 < re z` (`norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le`), and if `‖f‖ ≤ M` on
  `[0, T]`, then `‖G_T z‖ ≤ M exp (-T re z) / (-re z)` for `re z < 0`
  (`norm_intervalIntegral_mul_cexp_neg_mul_le_of_re_neg`).

By `intervalIntegral_ofReal_cpow_neg_sub_one`, the substitution `x = exp t` identifies
`∫ x in u..v, x ^ (-z - 1)` with the truncated Laplace transform `∫ t in log u..log v, exp (-z t)`
of the constant function `1`; this links Dirichlet series, via integrals against `x ^ (-z - 1)`, to
Laplace transforms of step functions `t ↦ a ⌊exp t⌋₊`.

These are the analytic inputs of Newman's contour argument for his Tauberian theorem.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Complex Interval

namespace TauCeti

variable {f : ℝ → ℂ} {M T : ℝ}

/-- Multiplying by the exponential kernel `cexp (-z t)` does not change almost-everywhere strong
measurability. -/
theorem aestronglyMeasurable_mul_cexp_neg_mul_iff {μ : Measure ℝ} (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ f t * cexp (-z * t)) μ ↔ AEStronglyMeasurable f μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul (g := fun t : ℝ ↦ cexp (-z * t))
    (by fun_prop : Continuous _).aestronglyMeasurable⟩
  have := h.mul (g := fun t : ℝ ↦ cexp (z * t)) (by fun_prop : Continuous _).aestronglyMeasurable
  simpa [Pi.mul_def, mul_assoc, ← Complex.exp_add] using this

/-- **Truncated Laplace transforms are entire.** For `f` with values in a complex normed space, the
function `z ↦ ∫ t in a..b, exp (-z t) • f t` is complex differentiable everywhere. If `f` is not
interval integrable on `[a, b]`, it is identically `0`. -/
theorem differentiable_intervalIntegral_cexp_neg_mul_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {a b : ℝ} :
    Differentiable ℂ fun z : ℂ ↦ ∫ t in a..b, cexp (-z * t) • f t := by
  by_cases hf : IntervalIntegrable f volume a b
  swap
  · have h0 : (fun z : ℂ ↦ ∫ t in a..b, cexp (-z * t) • f t) = fun _ ↦ 0 := funext fun z ↦
      intervalIntegral.integral_undef ((intervalIntegrable_cexp_neg_mul_smul_iff z).not.mpr hf)
    rw [h0]
    exact differentiable_const _
  have hc : HasCompactSupport ((Ι a b).indicator f) :=
    .intro isCompact_uIcc fun t ht ↦ indicator_of_notMem (fun h ↦ ht (uIoc_subset_uIcc h)) f
  have h := differentiable_integral_cexp_apply_smul_of_hasCompactSupport
    (Φ := fun t : ℝ ↦ (-(t : ℂ)) • ContinuousLinearMap.id ℂ ℂ) (by fun_prop)
    (hf.def'.integrable_indicator measurableSet_uIoc) hc
  convert! h.const_smul (if a ≤ b then 1 else -1 : ℝ) using 1
  ext z
  rw [Pi.smul_apply, intervalIntegral.intervalIntegral_eq_integral_uIoc,
    ← integral_indicator measurableSet_uIoc]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [indicator_smul_apply, mul_comm z]

/-- **Truncated Laplace transforms are entire**, for scalar functions and with the kernel on the
right: `z ↦ ∫ t in a..b, f t * exp (-z t)` is complex differentiable everywhere. If `f` is not
interval integrable on `[a, b]`, it is identically `0`. -/
theorem differentiable_intervalIntegral_mul_cexp_neg_mul {a b : ℝ} :
    Differentiable ℂ fun z : ℂ ↦ ∫ t in a..b, f t * cexp (-z * t) := by
  simpa only [smul_eq_mul, mul_comm (f _)] using
    differentiable_intervalIntegral_cexp_neg_mul_smul (f := f)

/-- **The derivative of a truncated Laplace transform.** If `f` is interval integrable on `[a, b]`,
the derivative of `w ↦ ∫ t in a..b, exp (-w t) • f t` at `z` is the truncated transform
`∫ t in a..b, exp (-z t) • (-t) • f t` of `t ↦ -t • f t`. -/
theorem hasDerivAt_intervalIntegral_cexp_neg_mul_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in a..b, cexp (-w * t) • f t)
      (∫ t in a..b, cexp (-z * t) • (-(t : ℂ)) • f t) z := by
  have hint (g : ℝ → E) (hg : IntervalIntegrable g volume a b) (w : ℂ) :
      AEStronglyMeasurable (fun t : ℝ ↦ cexp (-w * t) • g t) (volume.restrict (Ι a b)) :=
    ((intervalIntegrable_cexp_neg_mul_smul_iff w).mpr hg).def'.aestronglyMeasurable
  have hf' : IntervalIntegrable (fun t : ℝ ↦ (-(t : ℂ)) • f t) volume a b :=
    hf.continuousOn_smul (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w t ↦ cexp (-w * t) • (-(t : ℂ)) • f t)
    (bound := fun t ↦ Real.exp ((‖z‖ + 1) * |t|) * |t| * ‖f t‖) (Metric.ball_mem_nhds z one_pos)
    (.of_forall (hint f hf)) ((intervalIntegrable_cexp_neg_mul_smul_iff z).mpr hf) (hint _ hf' z)
    (.of_forall fun t _ w hw ↦ ?_) (hf.norm.continuousOn_mul (by fun_prop))
    (.of_forall fun t _ w _ ↦ ?_)).2
  · have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_le_norm_add_norm_sub' w z
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    have hre : -w.re * t ≤ (‖z‖ + 1) * |t| :=
      calc -w.re * t ≤ |w.re| * |t| := by rw [neg_mul, ← abs_mul]; exact neg_le_abs _
        _ ≤ (‖z‖ + 1) * |t| := by gcongr; exact (Complex.abs_re_le_norm w).trans hw'
    rw [norm_smul, norm_smul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    gcongr
  · simpa only [Pi.neg_apply, id_eq, mul_smul, neg_one_mul, one_mul, neg_mul, smul_neg,
      neg_smul] using
      (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).smul_const (f t)

/-- **The iterated derivatives of a truncated Laplace transform.** If `f` is interval integrable on
`[a, b]`, the `n`-th derivative of `w ↦ ∫ t in a..b, exp (-w t) • f t` is the truncated transform
`z ↦ ∫ t in a..b, exp (-z t) • (-t) ^ n • f t` of `t ↦ (-t) ^ n • f t`. -/
theorem iteratedDeriv_intervalIntegral_cexp_neg_mul_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ ∫ t in a..b, cexp (-w * t) • f t) =
      fun z ↦ ∫ t in a..b, cexp (-z * t) • (-(t : ℂ)) ^ n • f t := by
  induction n generalizing f with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_smul]
  | succ n ih =>
    have hf' : IntervalIntegrable (fun t : ℝ ↦ (-(t : ℂ)) • f t) volume a b :=
      hf.continuousOn_smul (by fun_prop)
    rw [iteratedDeriv_succ',
      funext fun z ↦ (hasDerivAt_intervalIntegral_cexp_neg_mul_smul hf z).deriv, ih hf']
    simp only [pow_succ, mul_smul]

/-- For `0 ≤ T`, the norm of the truncated Laplace transform `∫ t in 0..T, exp (-z t) • f t` is at
most `∫ t in 0..T, ‖f t‖` for `0 ≤ re z`, and at most `exp (-T re z)` times this for `re z ≤ 0`. No
integrability is assumed: if `f` is not interval integrable on `[0, T]`, the transform is `0`. -/
theorem norm_intervalIntegral_cexp_neg_mul_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} (hT : 0 ≤ T) (z : ℂ) :
    ‖∫ t in (0 : ℝ)..T, cexp (-z * t) • f t‖ ≤
      Real.exp (T * max 0 (-z.re)) * ∫ t in (0 : ℝ)..T, ‖f t‖ := by
  by_cases hf : IntervalIntegrable f volume 0 T
  swap
  · rw [intervalIntegral.integral_undef ((intervalIntegrable_cexp_neg_mul_smul_iff z).not.mpr hf),
      norm_zero]
    exact mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hT (.of_forall fun t ht ↦ ?_)
    (hf.norm.const_mul _)
  rw [norm_smul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm T]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_max_right 0 (-z.re)) ht.1.le).trans
    (mul_le_mul_of_nonneg_left ht.2 (le_max_left 0 (-z.re)))

/-- Pointwise bound on the Laplace integrand: if `‖w‖ ≤ M`, then
`‖w * exp (-z t)‖ ≤ M * exp (-re z * t)` for real `t`. -/
theorem norm_mul_cexp_neg_mul_le {w z : ℂ} {t : ℝ} (h : ‖w‖ ≤ M) :
    ‖w * cexp (-z * t)‖ ≤ M * Real.exp (-z.re * t) := by
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- For `0 < re z`, the Laplace integrand of a function bounded on `[0, ∞)` is integrable there. -/
theorem integrableOn_mul_cexp_neg_mul (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ f t * cexp (-z * t)) (Ici 0) := by
  refine Integrable.mono' (((integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (exp_neg_integrableOn_Ioi 0 hz)).const_mul M)
    (hf.mul (by fun_prop : Continuous fun t : ℝ ↦ cexp (-z * t)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_)
  exact norm_mul_cexp_neg_mul_le (hbound t ht)

/-- **Tail bound.** For `0 < re z` and `0 ≤ T`, the Laplace transform of a function bounded by
`M` on `[0, ∞)` differs from its truncation at `T` by at most `M exp (-T re z) / re z`. -/
theorem norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) (hT : 0 ≤ T) :
    ‖(∫ t in Ici (0 : ℝ), f t * cexp (-z * t)) - ∫ t in (0 : ℝ)..T, f t * cexp (-z * t)‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
  have hint := integrableOn_mul_cexp_neg_mul hf hbound hz
  rw [integral_Ici_eq_integral_Ioi, ← intervalIntegral.integral_interval_add_Ioi
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hint) (hint.mono_set (Ioi_subset_Ici hT)),
    add_sub_cancel_left]
  calc ‖∫ t in Ioi T, f t * cexp (-z * t)‖ ≤ ∫ t in Ioi T, M * Real.exp (-z.re * t) := by
        refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (by linarith) T).const_mul M)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            norm_mul_cexp_neg_mul_le (hbound t (hT.trans (le_of_lt ht))))
    _ = M * Real.exp (-z.re * T) / z.re := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), neg_div_neg_eq, mul_div_assoc]

/-- **Left half-plane bound.** For `re z < 0` and `0 ≤ T`, the truncated Laplace transform of a
function bounded by `M` on `[0, T]` is at most `M exp (-T re z) / (-re z)`. -/
theorem norm_intervalIntegral_mul_cexp_neg_mul_le_of_re_neg
    (hbound : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ M) {z : ℂ} (hz : z.re < 0) (hT : 0 ≤ T) :
    ‖∫ t in (0 : ℝ)..T, f t * cexp (-z * t)‖ ≤ M * Real.exp (-z.re * T) / -z.re := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 ⟨le_rfl, hT⟩)
  have hg : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-z.re * t)) (Iic T) :=
    (integrableOn_exp_mul_Iic (by linarith) T).const_mul M
  calc ‖∫ t in (0 : ℝ)..T, f t * cexp (-z * t)‖
      ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (-z.re * t) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hT (.of_forall fun t ht ↦
          norm_mul_cexp_neg_mul_le (hbound t (Ioc_subset_Icc_self ht)))
          ((by fun_prop : Continuous fun t : ℝ ↦ M * Real.exp (-z.re * t)).intervalIntegrable _ _)
    _ ≤ ∫ t in Iic T, M * Real.exp (-z.re * t) := by
        rw [intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set hg (.of_forall fun t ↦ by positivity)
          (.of_forall fun t ht ↦ (Ioc_subset_Iic_self ht : t ∈ Iic T))
    _ = M * Real.exp (-z.re * T) / -z.re := by
        rw [integral_const_mul, integral_exp_mul_Iic (by linarith), mul_div_assoc]

/-- **Holomorphy of the Laplace transform.** If `f` is bounded on `[0, ∞)`, its Laplace transform
`z ↦ ∫ t in Ici 0, f t * exp (-z t)` is complex differentiable on the half-plane `0 < re z`. -/
theorem differentiableOn_integral_mul_cexp_neg_mul
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in Ici (0 : ℝ), f t * cexp (-z * t)) {z | 0 < z.re} := by
  by_cases hf : AEStronglyMeasurable f (volume.restrict (Ici 0))
  swap
  · have : (fun z : ℂ ↦ ∫ t in Ici (0 : ℝ), f t * cexp (-z * t)) = fun _ ↦ 0 :=
      funext fun z ↦ integral_undef fun h ↦
        hf ((aestronglyMeasurable_mul_cexp_neg_mul_iff z).1 h.aestronglyMeasurable)
    rw [this]
    exact differentiableOn_const _
  refine differentiableOn_of_hasLaplace_re_gt (f := f) (a := 0) fun z (hz : 0 < z.re) ↦ ?_
  rw [← hasLaplace_restrict_Ici_iff]
  refine HasLaplace.intro ?_ ?_
  · simpa only [IntegrableOn, smul_eq_mul, mul_comm (cexp _) (f _)] using
      integrableOn_mul_cexp_neg_mul hf hbound hz
  · simp only [smul_eq_mul, mul_comm (cexp _) (f _)]

end TauCeti
