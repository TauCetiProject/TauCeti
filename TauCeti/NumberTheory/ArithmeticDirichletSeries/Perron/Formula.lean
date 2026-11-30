/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.NumberTheory.LSeries.Continuity

/-!
# The arithmetic Perron formula

`TauCeti.truncatedPerronKernel` is the Perron kernel of a single ratio `x`.  This file applies it
to an absolutely convergent `L`-series: the integral over the truncated segment of the series
against the Perron integrand is the series of the individual kernels, one for each `x / n`.

## Main results

* `TauCeti.integral_LSeries_mul_perronIntegrand`: the interchange of the integral with the series.
* `TauCeti.truncatedPerron_LSeries`: the truncated summatory formula, as a series of truncated
  Perron kernels at the ratios `x / n`.
* `TauCeti.summable_mul_truncatedPerronKernel_div`: absolute convergence of that kernel series.
* `TauCeti.norm_truncatedPerron_LSeries_sub_tsum_step_le`: the finite-height error bound with
  the half-weighted step, including a possible integer endpoint.
* `TauCeti.norm_mul_rpow_div_abs_log_le_norm_term`: away from the cutoff, the error at a single
  index is a fixed multiple of the `L`-series term.
* `TauCeti.norm_truncatedPerron_LSeries_sub_sum_le`: the off-norm form, comparing the truncated
  integral with the sharp partial sum `∑_{n < x} f n`.
* `TauCeti.tendsto_truncatedPerron_LSeries`: the limiting form, at every positive `x`.
* `TauCeti.tsum_mul_perronStep_natCast`: the limit at an integer endpoint, where the endpoint
  enters with the customary half weight `f N / 2`.
* `TauCeti.tendsto_truncatedPerron_LSeries_natCast`: that limit read off directly, as the finite
  sum below `N` together with `f N / 2`.

## References

* H. Davenport, *Multiplicative Number Theory*, chapter 17, for Perron's formula and the
  half weight at an integer endpoint.
-/

public section

namespace TauCeti

open Complex Filter MeasureTheory Topology

open scoped ENNReal Real

variable {f : ℕ → ℂ} {x c T : ℝ}

private theorem norm_term_mul_perronIntegrand_le (hx : 0 < x) (hc : 0 < c) (n : ℕ) (t : ℝ) :
    ‖LSeries.term f ((c : ℂ) + t * I) n * perronIntegrand x c t‖ ≤
      ‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c) := by
  have hge : c ≤ Real.sqrt (c ^ 2 + t ^ 2) :=
    (Real.sqrt_sq hc.le).ge.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
  calc
    _ ≤ ‖LSeries.term f (c : ℂ) n‖ * (x ^ c / Real.sqrt (c ^ 2 + t ^ 2)) := by
      rw [norm_mul, norm_perronIntegrand hx]
      gcongr
      exact LSeries.norm_term_le_of_re_le_re f (by simp) n
    _ ≤ _ := by gcongr

/-- The termwise lower integrals of `‖term f (c + i t) n * perronIntegrand x c t‖` over the
truncated segment have finite total sum, where the `L`-series converges absolutely on the line
`Re s = c`.  This is the `L¹` hypothesis of `MeasureTheory.integral_tsum`. -/
private theorem lintegral_norm_term_mul_perronIntegrand_ne_top (hx : 0 < x) (hc : 0 < c)
    (h : LSeriesSummable f (c : ℂ)) :
    ∑' n : ℕ, ∫⁻ t in Set.Ioc (-T) T,
        ‖LSeries.term f ((c : ℂ) + t * I) n * perronIntegrand x c t‖ₑ ≠ ∞ := by
  have hstep : ∀ n : ℕ, ∫⁻ t in Set.Ioc (-T) T,
      ‖LSeries.term f ((c : ℂ) + t * I) n * perronIntegrand x c t‖ₑ ≤
        ENNReal.ofReal (‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c)) * ENNReal.ofReal (2 * T) := by
    intro n
    have hbd : ∀ t : ℝ, ‖LSeries.term f ((c : ℂ) + t * I) n * perronIntegrand x c t‖ₑ ≤
        ENNReal.ofReal (‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c)) := by
      intro t
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_term_mul_perronIntegrand_le hx hc n t)
    calc ∫⁻ t in Set.Ioc (-T) T, ‖LSeries.term f ((c : ℂ) + t * I) n * perronIntegrand x c t‖ₑ
        ≤ ∫⁻ _ in Set.Ioc (-T) T,
            ENNReal.ofReal (‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c)) := lintegral_mono hbd
      _ = ENNReal.ofReal (‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c)) * ENNReal.ofReal (2 * T) := by
          have hlen : T - -T = 2 * T := by ring
          rw [setLIntegral_const, Real.volume_Ioc, hlen]
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (h.norm.mul_right _)]
  exact ENNReal.ofReal_lt_top

/-- **The interchange.**  Where the `L`-series converges absolutely on the line `Re s = c`, the
integral over the truncated segment of the series times the Perron integrand is the series of the
integrals. -/
theorem integral_LSeries_mul_perronIntegrand (hx : 0 < x) (hc : 0 < c)
    (h : LSeriesSummable f (c : ℂ)) :
    ∫ t in Set.Ioc (-T) T, (∑' n : ℕ, LSeries.term f ((c : ℂ) + t * I) n) * perronIntegrand x c t
      = ∑' n : ℕ, ∫ t in Set.Ioc (-T) T,
          LSeries.term f ((c : ℂ) + t * I) n * perronIntegrand x c t := by
  rw [← MeasureTheory.integral_tsum (fun n ↦ ?_) (lintegral_norm_term_mul_perronIntegrand_ne_top
    hx hc h)]
  · exact integral_congr_ae (.of_forall fun t ↦ tsum_mul_right.symm)
  · exact ((TauCeti.LSeries.continuous_term_vertical f (c : ℂ) n).mul
      (continuous_perronIntegrand hx.ne' hc.ne')).aestronglyMeasurable

/-- **Collecting a term into the integrand.**  The `n`-th `L`-series term against the Perron
integrand at `x` is the coefficient `f n` against the Perron integrand at the ratio `x / n`. -/
theorem term_mul_perronIntegrand (hx : 0 ≤ x) (hc : c ≠ 0) (n : ℕ) (t : ℝ) :
    LSeries.term f ((c : ℂ) + t * I) n * perronIntegrand x c t =
      f n * perronIntegrand (x / n) c t := by
  have hline : (c : ℂ) + t * I ≠ 0 := fun h ↦ hc (by simpa using congrArg Complex.re h)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, zero_mul, Nat.cast_zero, div_zero, perronIntegrand_def,
      Complex.ofReal_zero, Complex.zero_cpow hline, zero_div, mul_zero]
  · rw [LSeries.term_of_ne_zero hn, perronIntegrand_def, perronIntegrand_def,
      Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
    ring

/-- Absolute convergence of the Perron kernel series follows from absolute convergence of the
`L`-series at the real abscissa `c > 0`. The height `T` may have either sign. -/
theorem summable_mul_truncatedPerronKernel_div (hx : 0 ≤ x) (hc : 0 < c)
    (hf : LSeriesSummable f (c : ℂ)) :
    Summable (fun n : ℕ ↦ f n * truncatedPerronKernel (x / n) c T) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  refine .of_norm (.of_nonneg_of_le (fun n ↦ norm_nonneg _) ?_
    (hf.norm.mul_left ((2 * π)⁻¹ * (x ^ c / c * |T - -T|))))
  intro n
  rw [truncatedPerronKernel_def, mul_left_comm, ← intervalIntegral.integral_const_mul,
    norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π)]
  simp_rw [← term_mul_perronIntegrand hx.le hc.ne']
  calc
    _ ≤ (2 * π)⁻¹ * (‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c) * |T - -T|) := by
      gcongr
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
        norm_term_mul_perronIntegrand_le hx hc n t
    _ = _ := by ring

/-- **The truncated Perron formula for an `L`-series.**  Where the series converges absolutely on
the line `Re s = c`, the truncated Perron integral of the series is the series of the truncated
Perron kernels at the ratios `x / n`. -/
theorem truncatedPerron_LSeries (hx : 0 < x) (hc : 0 < c) (hT : 0 ≤ T)
    (h : LSeriesSummable f (c : ℂ)) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, LSeries f ((c : ℂ) + t * I) * perronIntegrand x c t
      = ∑' n : ℕ, f n * truncatedPerronKernel (x / n) c T := by
  have hle : -T ≤ T := by linarith
  -- Mathlib exports no equation lemma for `LSeries`, so its defining equation is named here
  -- rather than left to unfold silently inside the rewrite below.
  have hLSeries : ∀ t : ℝ,
      LSeries f ((c : ℂ) + t * I) = ∑' n : ℕ, LSeries.term f ((c : ℂ) + t * I) n := fun _ ↦ rfl
  rw [intervalIntegral.integral_of_le hle]
  simp only [hLSeries]
  rw [integral_LSeries_mul_perronIntegrand hx hc h, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [truncatedPerronKernel_def, intervalIntegral.integral_of_le hle,
    integral_congr_ae (.of_forall fun t ↦ term_mul_perronIntegrand hx.le hc.ne' n t),
    MeasureTheory.integral_const_mul]
  ring

/-- Off the support endpoints the step weight kills every index outside `Finset.Ico 1 ⌈x⌉₊`: the
index `0` because `x / 0` is `0`, an index above `x` because there `x / n < 1`, and the index `x`
itself, if it is one, because `f` vanishes there. -/
private theorem mul_perronStep_div_eq_zero_of_notMem (f : ℕ → ℂ)
    (hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ n) {n : ℕ} (hn : n ∉ Finset.Ico 1 ⌈x⌉₊) :
    f n * perronStep (x / n) = 0 := by
  rcases eq_or_ne (f n) 0 with hfn | hfn
  · rw [hfn, zero_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.cast_zero, div_zero, perronStep_of_lt_one zero_lt_one, mul_zero]
  · have hge : ⌈x⌉₊ ≤ n := by
      simp only [Finset.mem_Ico, not_and, not_lt] at hn
      exact hn hn0
    have hcast : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hxn : x < n := lt_of_le_of_ne (Nat.ceil_le.1 hge) (hoff n hfn)
    rw [perronStep_of_lt_one ((div_lt_one hcast).2 hxn), mul_zero]

/-- **The Perron step series is a sharp partial sum.**  When `x` is not a natural number at which
`f` is nonzero, the step weights are `1` at the indices below `x` and `0` at those above it, so
only `n < x` contributes. -/
theorem tsum_mul_perronStep_div (f : ℕ → ℂ) (hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ n) :
    ∑' n : ℕ, f n * perronStep (x / n) = ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, f n := by
  rw [tsum_eq_sum fun n hn ↦ mul_perronStep_div_eq_zero_of_notMem f hoff hn]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Finset.mem_Ico] at hn
  have hcast : (0 : ℝ) < n := Nat.cast_pos.2 hn.1
  rw [perronStep_of_one_lt ((one_lt_div hcast).2 (Nat.lt_ceil.1 hn.2)), mul_one]

/-- **The smoothed-step error away from the cutoff.**  When `n ≤ x / 2` or `2 x ≤ n`, the ratio
`x / n` is at least `2` or at most `1 / 2`, so `|log (x / n)| ≥ log 2` and the smoothed-step
error at index `n` is a fixed multiple of `‖LSeries.term f c n‖`. -/
theorem norm_mul_rpow_div_abs_log_le_norm_term (hx : 0 < x) (hT : 0 < T) (f : ℕ → ℂ) {n : ℕ}
    (hn : 0 < n) (h : (n : ℝ) ≤ x / 2 ∨ 2 * x ≤ n) :
    ‖f n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)) ≤
      x ^ c / (π * T * Real.log 2) * ‖LSeries.term f (c : ℂ) n‖ := by
  have hcast : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog : Real.log 2 ≤ |Real.log (x / n)| := by
    rcases h with h | h
    · exact (Real.log_le_log two_pos ((le_div_iff₀ hcast).mpr (by linarith))).trans
        (le_abs_self _)
    · have hmono := Real.log_le_log (div_pos hx hcast) (show x / n ≤ 2⁻¹ by
        rw [div_le_iff₀ hcast]; linarith)
      rw [Real.log_inv] at hmono
      exact (le_neg.mp hmono).trans (neg_le_abs _)
  calc
    _ ≤ ‖f n‖ * ((x / n) ^ c / (π * T * Real.log 2)) := by gcongr
    _ = _ := by
      simp only [LSeries.norm_term_eq, hn.ne', ite_false, ofReal_re, Real.div_rpow hx.le hcast.le]
      ring

/-- Beyond `2 x` the error at index `n` is bounded by
`norm_mul_rpow_div_abs_log_le_norm_term`, so absolute convergence of the `L`-series on the line
makes the error series summable. -/
private theorem summable_norm_mul_kernelError (hx : 0 < x) (hT : 0 < T)
    (h : LSeriesSummable f (c : ℂ)) :
    Summable fun n : ℕ ↦ ‖f n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)) := by
  have hg : Summable fun n : ℕ ↦ x ^ c / (π * T * Real.log 2) * ‖LSeries.term f (c : ℂ) n‖ :=
    (summable_norm_iff.2 h).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [Filter.eventually_ge_atTop ⌈2 * x⌉₊, Filter.eventually_gt_atTop 0] with n hn hn0
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_mul_rpow_div_abs_log_le_norm_term hx hT f hn0 (.inr (Nat.ceil_le.1 hn))

private theorem norm_mul_truncatedPerronKernel_sub_step_le (hx : 0 < x) (hc : 0 < c) (hT : 0 < T)
    (f : ℕ → ℂ) (n : ℕ) :
    ‖f n * truncatedPerronKernel (x / n) c T - f n * perronStep (x / n)‖
      ≤ ‖f n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)) +
        (if x = n then ‖f n‖ / 2 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [truncatedPerronKernel_zero, hx.ne', Real.zero_rpow hc.ne']
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [← mul_sub, norm_mul]
  by_cases he : x = n
  · rw [(div_eq_one_iff_eq hn.ne').2 he, ite_eq_left he, perronStep_one]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left (norm_truncatedPerronKernel_one_sub_half_le hc hT.le)
      (norm_nonneg _)).trans_eq (by ring)
  · rw [ite_eq_right he, add_zero]
    exact mul_le_mul_of_nonneg_left
      (norm_truncatedPerronKernel_sub_step_le (div_pos hx hn)
        (fun hh ↦ he ((div_eq_one_iff_eq hn.ne').1 hh)) hc hT) (norm_nonneg _)

/-- The Perron step series has finite support, including at a natural-number cutoff. -/
theorem summable_mul_perronStep_div (f : ℕ → ℂ) (x : ℝ) :
    Summable (fun n : ℕ ↦ f n * perronStep (x / n)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 1)) fun n hn ↦ ?_
  have hn₀ : ⌊x⌋₊ < n := by simpa using hn
  have hxn := Nat.lt_of_floor_lt hn₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hn₀)
  rw [perronStep_of_lt_one ((div_lt_one hn').2 hxn), mul_zero]

/-- Finite-height Perron error relative to the half-weighted sum. At a natural-number cutoff
`x`, the endpoint contributes at most `‖f ⌊x⌋₊‖/2` in addition to the off-endpoint error. -/
theorem norm_truncatedPerron_LSeries_sub_tsum_step_le (hx : 0 < x) (hc : 0 < c) (hT : 0 < T)
    (h : LSeriesSummable f (c : ℂ)) :
    ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, LSeries f ((c : ℂ) + t * I) * perronIntegrand x c t)
        - ∑' n : ℕ, f n * perronStep (x / n)‖
      ≤ (∑' n : ℕ, ‖f n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|))) +
        if x = ⌊x⌋₊ then ‖f ⌊x⌋₊‖ / 2 else 0 := by
  have herr := summable_norm_mul_kernelError hx hT h
  have heq (n : ℕ) : x = n ↔ n = ⌊x⌋₊ ∧ x = ⌊x⌋₊ := by
    constructor
    · intro hn
      simp [hn]
    · rintro ⟨rfl, he⟩
      exact he
  have he (n : ℕ) : (if x = n then ‖f n‖ / 2 else 0) =
      (if n = ⌊x⌋₊ then (if x = ⌊x⌋₊ then ‖f ⌊x⌋₊‖ / 2 else 0) else 0) := by
    by_cases hn : n = ⌊x⌋₊
    · subst n
      rw [ite_eq_left rfl]
    · rw [ite_eq_right hn, ite_eq_right (fun hx' ↦ hn ((heq n).mp hx').1)]
  have hE : Summable (fun n : ℕ ↦ if x = n then ‖f n‖ / 2 else 0) := by
    refine summable_of_ne_finset_zero (s := {⌊x⌋₊}) fun n hn ↦ ?_
    rw [he n, ite_eq_right (by simpa using hn)]
  have hDnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_mul_truncatedPerronKernel_sub_step_le hx hc hT f) (herr.add hE)
  have hB := summable_mul_perronStep_div f x
  have hA := summable_mul_truncatedPerronKernel_div (T := T) hx.le hc h
  rw [truncatedPerron_LSeries hx hc hT.le h, ← hA.tsum_sub hB]
  refine (norm_tsum_le_tsum_norm hDnorm).trans <| (Summable.tsum_le_tsum
    (norm_mul_truncatedPerronKernel_sub_step_le hx hc hT f) hDnorm (herr.add hE)).trans_eq ?_
  rw [herr.tsum_add hE]
  exact congrArg (fun v : ℝ ↦ _ + v) ((tsum_congr he).trans (tsum_ite_eq _ _))

/-- **The off-norm arithmetic Perron formula.**  When `x` is not a natural number at which `f` is
nonzero, the truncated integral differs from the sharp partial sum `∑_{n < x} f n` by at most the
series of the smoothed-step kernel errors, a series that absolute convergence on the line makes
summable. -/
theorem norm_truncatedPerron_LSeries_sub_sum_le (hx : 0 < x) (hc : 0 < c) (hT : 0 < T)
    (hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ n) (h : LSeriesSummable f (c : ℂ)) :
    ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, LSeries f ((c : ℂ) + t * I) * perronIntegrand x c t)
        - ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, f n‖
      ≤ ∑' n : ℕ, ‖f n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)) := by
  rw [← tsum_mul_perronStep_div f hoff]
  have he : (if x = ⌊x⌋₊ then ‖f ⌊x⌋₊‖ / 2 else 0) = 0 := by
    split_ifs with hx'
    · have hz : f ⌊x⌋₊ = 0 := not_ne_iff.mp fun hf ↦ hoff ⌊x⌋₊ hf hx'
      simp [hz]
    · rfl
  simpa only [he, add_zero] using norm_truncatedPerron_LSeries_sub_tsum_step_le hx hc hT h

/-- Uniformly in heights `T ≥ 1`, the truncated Perron kernel at a positive ratio `y` is bounded by
the smoothed-step error at `y`, together with `1` once `y` exceeds `1 / 2`.  Above `1 / 2` the sharp
step may be nonzero and contributes that `1`; below it the step vanishes and the error alone
suffices, and at the excluded ratio `y = 1` the kernel is `π⁻¹ arctan (T / c)`. -/
private theorem norm_truncatedPerronKernel_le_bound (hy : 0 < y) (hc : 0 < c) (hT : 1 ≤ T) :
    ‖truncatedPerronKernel y c T‖
      ≤ y ^ c / (π * 1 * |Real.log y|) + (if 1 / 2 < y then 1 else 0) := by
  rcases eq_or_ne y 1 with rfl | hne
  · have hif : (if (1 : ℝ) / 2 < (1 : ℝ) then (1 : ℝ) else 0) = 1 := by norm_num
    rw [hif]
    have : (0 : ℝ) ≤ (1 : ℝ) ^ c / (π * 1 * |Real.log 1|) := by positivity
    linarith [norm_truncatedPerronKernel_one_le (c := c) hc.ne' T]
  have hlog : 0 < |Real.log y| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hy hne)
  have herr : ‖truncatedPerronKernel y c T - perronStep y‖ ≤ y ^ c / (π * 1 * |Real.log y|) := by
    refine (norm_truncatedPerronKernel_sub_step_le hy hne hc (by linarith)).trans ?_
    gcongr
  split_ifs with hhalf
  · have htri := norm_add_le (truncatedPerronKernel y c T - perronStep y) (perronStep y)
    rw [sub_add_cancel] at htri
    exact htri.trans (by gcongr; exact norm_perronStep_le_one _)
  · push Not at hhalf
    have hy1 : y < 1 := by linarith
    rw [add_zero, ← sub_zero (truncatedPerronKernel y c T),
      ← perronStep_of_lt_one hy1]
    exact herr

/-- Only the indices below `2 x` have ratio `x / n` above `1 / 2`, so a term supported there is a
finite sum and trivially summable. -/
private theorem summable_indicator_norm_of_half_lt (hx : 0 < x) (f : ℕ → ℂ) :
    Summable fun n : ℕ ↦ (if 1 / 2 < x / n then ‖f n‖ else 0) :=
  summable_of_ne_finset_zero (s := Finset.range ⌈2 * x⌉₊) fun n hn ↦ by
    simp only [Finset.mem_range, not_lt] at hn
    have hcast : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) (Nat.ceil_le.1 hn)
    have hle : x / n ≤ 1 / 2 := by rw [div_le_iff₀ hcast]; linarith [Nat.ceil_le.1 hn]
    exact ite_eq_right_iff.2 fun hc ↦ absurd hc (not_lt.2 hle)

/-- **The limiting arithmetic Perron formula.**  As the truncation height grows the integral tends
to the series of sharp steps `∑' n, f n * perronStep (x / n)`.  This holds at every positive `x`,
integer endpoints included; `TauCeti.tsum_mul_perronStep_natCast` evaluates the limit there. -/
theorem tendsto_truncatedPerron_LSeries (hx : 0 < x) (hc : 0 < c)
    (h : LSeriesSummable f (c : ℂ)) :
    Tendsto (fun T : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, LSeries f ((c : ℂ) + t * I) * perronIntegrand x c t) atTop
      (𝓝 (∑' n : ℕ, f n * perronStep (x / n))) := by
  have hfin := summable_indicator_norm_of_half_lt hx f
  have hpt : ∀ n : ℕ, Tendsto (fun T : ℝ ↦ f n * truncatedPerronKernel (x / n) c T) atTop
      (𝓝 (f n * perronStep (x / n))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp only [Nat.cast_zero, div_zero, truncatedPerronKernel_zero, mul_zero,
        perronStep_of_lt_one zero_lt_one]
      exact tendsto_const_nhds
    · exact ((tendsto_truncatedPerronKernel (div_pos hx (Nat.cast_pos.2 hn0)) hc).const_mul _)
  have hdom : ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      ‖f n * truncatedPerronKernel (x / n) c T‖ ≤
        ‖f n‖ * ((x / n) ^ c / (π * 1 * |Real.log (x / n)|)) +
          (if 1 / 2 < x / n then ‖f n‖ else 0) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Nat.cast_zero, div_zero, truncatedPerronKernel_zero, mul_zero, norm_zero]
      split_ifs <;> positivity
    · rw [norm_mul]
      have hbd := norm_truncatedPerronKernel_le_bound (div_pos hx (Nat.cast_pos.2 hn0)) hc hT
      split_ifs at hbd ⊢ with hhalf
      · nlinarith [norm_nonneg (f n), norm_nonneg (truncatedPerronKernel (x / n) c T)]
      · nlinarith [norm_nonneg (f n), norm_nonneg (truncatedPerronKernel (x / n) c T)]
  refine Tendsto.congr' ?_
    (tendsto_tsum_of_dominated_convergence
      ((summable_norm_mul_kernelError hx one_pos h).add hfin) hpt hdom)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (truncatedPerron_LSeries hx hc hT h).symm

/-- **The half weight at an integer endpoint.**  At `x = N` the step series is the partial sum
below `N` together with the customary half of the endpoint term. -/
theorem tsum_mul_perronStep_natCast {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    ∑' n : ℕ, f n * perronStep ((N : ℝ) / n) = (∑ n ∈ Finset.Ico 1 N, f n) + f N / 2 := by
  have hzero : ∀ n ∉ Finset.Ico 1 (N + 1), f n * perronStep ((N : ℝ) / n) = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Nat.cast_zero, div_zero, perronStep_of_lt_one zero_lt_one, mul_zero]
    · have hgt : N < n := by
        simp only [Finset.mem_Ico, not_and, not_lt, Nat.succ_le_iff] at hn
        exact hn hn0
      have hcast : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      have : (N : ℝ) < n := Nat.cast_lt.2 hgt
      rw [perronStep_of_lt_one ((div_lt_one hcast).2 this), mul_zero]
  rw [tsum_eq_sum hzero, Finset.sum_Ico_succ_top hN]
  have hNcast : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [div_self hNcast.ne', perronStep_one]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n hn ↦ ?_) (by ring)
  simp only [Finset.mem_Ico] at hn
  have hcast : (0 : ℝ) < n := Nat.cast_pos.2 hn.1
  rw [perronStep_of_one_lt ((one_lt_div hcast).2 (Nat.cast_lt.2 hn.2)), mul_one]

/-- **The arithmetic Perron formula at an integer endpoint.**  At `x = N` the truncated integral
tends to the sum of `f` below `N` together with half of the endpoint term. -/
theorem tendsto_truncatedPerron_LSeries_natCast {N : ℕ} (hN : 0 < N) (hc : 0 < c)
    (h : LSeriesSummable f (c : ℂ)) :
    Tendsto (fun T : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, LSeries f ((c : ℂ) + t * I) * perronIntegrand N c t) atTop
      (𝓝 ((∑ n ∈ Finset.Ico 1 N, f n) + f N / 2)) := by
  have hx : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [← tsum_mul_perronStep_natCast hN f]
  exact tendsto_truncatedPerron_LSeries hx hc h

end TauCeti
