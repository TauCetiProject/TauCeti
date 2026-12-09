/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Calculus.LogDeriv.TaylorSeries
import TauCeti.Analysis.Calculus.LogDeriv

/-!
# Convergence of formal logarithmic derivatives

This file connects the formal logarithmic derivative of a complex power series to its analytic
sum. If a power series has constant coefficient one and its analytic sum has no zero in a disk
about the origin, then its formal logarithmic derivative converges throughout that disk. Since the
analytic sum is `0` wherever the series diverges, no separate convergence hypothesis is needed.

The zero-free hypothesis is essential: the radius of the logarithmic derivative is limited by the
nearest zero of the original series, even when the original series converges farther.
Quantitatively, if the coefficients of `f - 1` have absolute sum less than one on a circle, the
file gives an explicit bound for the absolute coefficient sum of `f'/f` there.

## Main results

* `PowerSeries.hasSum_coeff_logDeriv_mul_pow_of_zeroFree`: evaluation of the formal
  logarithmic derivative throughout a zero-free disk.
* `PowerSeries.summable_norm_coeff_logDeriv_mul_pow_of_zeroFree`: absolute convergence of the
  formal logarithmic derivative throughout a zero-free disk.
* `PowerSeries.tsum_norm_coeff_logDeriv_mul_pow_succ_le`: an explicit bound for the absolute
  coefficient sum of the formal logarithmic derivative when `f` is close to `1`.
-/

public section

namespace PowerSeries

open Filter
open scoped Topology

private theorem coeff_logDeriv_recurrence (f : ℂ⟦X⟧) (hf0 : constantCoeff f = 1) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), coeff i (logDeriv f) * coeff (m - i) f =
      (m + 1) * coeff (m + 1) f := by
  have hformal := congrArg (coeff m) (logDeriv_mul f hf0)
  rw [coeff_mul, coeff_derivative] at hformal
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (logDeriv f) * coeff j f)] at hformal
  simpa [mul_comm] using hformal

/-- The coefficients of a formal logarithmic derivative are the normalized iterated derivatives
at zero of the analytic logarithmic derivative. -/
theorem coeff_logDeriv_eq_iteratedDeriv (f : ℂ⟦X⟧)
    (hf0 : constantCoeff f = 1)
    (hf : 0 < (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).radius) (n : ℕ) :
    coeff n (logDeriv f) =
      iteratedDeriv n
        (_root_.logDeriv
          (FormalMultilinearSeries.ofScalarsSum (E := ℂ) fun n ↦ coeff n f)) 0 /
          n.factorial := by
  let F := FormalMultilinearSeries.ofScalarsSum (E := ℂ) fun n ↦ coeff n f
  have hF : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f) 0 :=
    ((FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).hasFPowerSeriesOnBall hf)
      |>.hasFPowerSeriesAt
  have hT : TauCeti.taylorSeries F 0 = f := by
    ext k
    rw [hF.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  have hF₀ : F 0 = 1 := by
    rw [← TauCeti.constantCoeff_taylorSeries (f := F) (a := 0), hT, hf0]
  have hlog := hF.analyticAt.logDeriv (hF₀ ▸ one_ne_zero)
  have h := congrArg (coeff n) (hF.analyticAt.taylorSeries_logDeriv hF₀)
  rw [hlog.coeff_taylorSeries_eq_iteratedDeriv_div, hT] at h
  exact h.symm

private theorem hasFPowerSeriesOnBall_logDeriv_of_zeroFree (f : ℂ⟦X⟧)
    (hf0 : constantCoeff f = 1) {r : ENNReal} {R : NNReal}
    (hne : ∀ z : ℂ, ‖z‖ₑ < r →
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun n ↦ coeff n f) z ≠ 0)
    (hR0 : 0 < R) (hRr : (R : ENNReal) < r) :
    HasFPowerSeriesOnBall
      (_root_.logDeriv
        (FormalMultilinearSeries.ofScalarsSum (E := ℂ) fun n ↦ coeff n f))
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n (logDeriv f)) 0 R := by
  have hr := FormalMultilinearSeries.le_radius_ofScalars_of_ofScalarsSum_ne_zero _ hne
  let F := FormalMultilinearSeries.ofScalarsSum (E := ℂ) fun n ↦ coeff n f
  let G := _root_.logDeriv F
  have hR0e : (0 : ENNReal) < R := by exact_mod_cast hR0
  have hfr : 0 < (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).radius :=
    hR0e.trans (hRr.trans_le hr)
  have hr0 : 0 < r := hR0e.trans hRr
  have hseries :=
    ((FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).hasFPowerSeriesOnBall hfr).mono
      hr0 hr
  have hFa : AnalyticOnNhd ℂ F (Metric.eball 0 r) := by
    simpa [F, FormalMultilinearSeries.ofScalarsSum] using hseries.analyticOnNhd
  have hGa : AnalyticOnNhd ℂ G (Metric.eball 0 r) := by
    exact hFa.deriv.div hFa fun w hw ↦ hne w (by
      simpa only [Metric.mem_eball, edist_zero_right] using hw)
  have hG0 : AnalyticAt ℂ G 0 := hGa 0 (Metric.mem_eball_self hr0)
  have hTaylor := hG0.hasFPowerSeriesAt
  have hcoeff : (fun n ↦ coeff n (logDeriv f)) =
      fun n ↦ iteratedDeriv n G 0 / n.factorial := by
    funext n
    simpa [G, F] using coeff_logDeriv_eq_iteratedDeriv f hf0 hfr n
  have hformal : (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f.logDeriv) =
      FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ iteratedDeriv n G 0 / n.factorial) := by
    rw [hcoeff]
  rw [← hformal] at hTaylor
  have hclosed : Metric.closedBall (0 : ℂ) R ⊆ Metric.eball 0 r := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_eball, edist_zero_right]
    rw [eNorm_eq_nnNorm]
    exact (ENNReal.coe_le_coe.mpr (by exact_mod_cast hw)).trans_lt hRr
  have hRseries := (hGa.differentiableOn.mono hclosed).hasFPowerSeriesOnBall hR0
  obtain ⟨r₀, hr₀⟩ := hTaylor
  exact hr₀.exchange_radius hRseries

/-- **A formal logarithmic derivative sums to the analytic logarithmic derivative throughout a
zero-free disk.** Let `f` be a complex power series with constant coefficient one. If its analytic
sum has no zero in a disk about the origin (the sum is `0` where the series does not converge, so
this already puts the disk inside the disk of convergence), then the coefficient series of
`f.logDeriv` sums to the analytic logarithmic derivative at every point of that disk. -/
theorem hasSum_coeff_logDeriv_mul_pow_of_zeroFree (f : ℂ⟦X⟧)
    (hf0 : constantCoeff f = 1) {r : ENNReal}
    (hne : ∀ z : ℂ, ‖z‖ₑ < r →
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun n ↦ coeff n f) z ≠ 0)
    {z : ℂ} (hz : ‖z‖ₑ < r) :
    HasSum (fun n : ℕ ↦ coeff n (logDeriv f) * z ^ n)
      (_root_.logDeriv
        (FormalMultilinearSeries.ofScalarsSum (E := ℂ) fun n ↦ coeff n f) z) := by
  obtain ⟨R, hzR, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hz
  have hRpos : 0 < R := by
    have hRpos' : (0 : ENNReal) < (R : ENNReal) :=
      (bot_le : (0 : ENNReal) ≤ ‖z‖ₑ).trans_lt hzR
    exact_mod_cast hRpos'
  have hlogSeries := hasFPowerSeriesOnBall_logDeriv_of_zeroFree f hf0 hne hRpos hRr
  have hzBall : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
    exact eNorm_lt_coe.mp hzR
  simpa [mul_comm] using hlogSeries.hasSum hzBall

/-- A formal logarithmic derivative converges absolutely throughout a zero-free disk. -/
theorem summable_norm_coeff_logDeriv_mul_pow_of_zeroFree (f : ℂ⟦X⟧)
    (hf0 : constantCoeff f = 1) {r : ENNReal}
    (hne : ∀ z : ℂ, ‖z‖ₑ < r →
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun n ↦ coeff n f) z ≠ 0)
    {z : ℂ} (hz : ‖z‖ₑ < r) :
    Summable fun n : ℕ ↦ ‖coeff n (logDeriv f) * z ^ n‖ := by
  obtain ⟨R, hzR, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hz
  have hRpos : 0 < R := by
    have hRpos' : (0 : ENNReal) < (R : ENNReal) :=
      (bot_le : (0 : ENNReal) ≤ ‖z‖ₑ).trans_lt hzR
    exact_mod_cast hRpos'
  have hseries := hasFPowerSeriesOnBall_logDeriv_of_zeroFree f hf0 hne hRpos hRr
  have hz' : z ∈ Metric.eball (0 : ℂ)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n (logDeriv f)).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact hzR.trans_le hseries.r_le
  exact ((FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n (logDeriv f))
    |>.summable_norm_apply hz').congr fun n ↦ by
      simp [mul_comm]

/-- A formal logarithmic derivative converges throughout a zero-free disk. -/
theorem summable_coeff_logDeriv_mul_pow_of_zeroFree (f : ℂ⟦X⟧)
    (hf0 : constantCoeff f = 1) {r : ENNReal}
    (hne : ∀ z : ℂ, ‖z‖ₑ < r →
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun n ↦ coeff n f) z ≠ 0)
    {z : ℂ} (hz : ‖z‖ₑ < r) :
    Summable fun n : ℕ ↦ coeff n (logDeriv f) * z ^ n :=
  (summable_norm_coeff_logDeriv_mul_pow_of_zeroFree f hf0 hne hz).of_norm

/-- One step of the coefficient recurrence, in absolute value: the degree-`m` coefficient of
`f'/f`, weighted by `r ^ (m + 1)`, is bounded by the matching term of `r f'(r)` plus the earlier
weighted coefficients against the weighted coefficients of `f - 1`. -/
private theorem norm_coeff_logDeriv_mul_pow_succ_le (f : ℂ⟦X⟧) (hf0 : constantCoeff f = 1)
    {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ‖coeff m (logDeriv f)‖ * r ^ (m + 1) ≤
      ((m + 1 : ℕ) : ℝ) * ‖coeff (m + 1) f‖ * r ^ (m + 1) +
        ∑ i ∈ Finset.range m, ‖coeff i (logDeriv f)‖ * r ^ (i + 1) *
          (‖coeff (m - i) f‖ * r ^ (m - i)) := by
  have hrec := coeff_logDeriv_recurrence f hf0 m
  rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hf0,
    mul_one] at hrec
  have hcoeff : coeff m (logDeriv f) = (m + 1 : ℂ) * coeff (m + 1) f -
      ∑ i ∈ Finset.range m, coeff i (logDeriv f) * coeff (m - i) f := by
    rw [← hrec]
    ring
  have hnorm : ‖coeff m (logDeriv f)‖ ≤ ((m + 1 : ℕ) : ℝ) * ‖coeff (m + 1) f‖ +
      ∑ i ∈ Finset.range m, ‖coeff i (logDeriv f)‖ * ‖coeff (m - i) f‖ := by
    rw [hcoeff]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_mul]
      norm_cast
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)
  calc
    ‖coeff m (logDeriv f)‖ * r ^ (m + 1) ≤ (((m + 1 : ℕ) : ℝ) * ‖coeff (m + 1) f‖ +
        ∑ i ∈ Finset.range m, ‖coeff i (logDeriv f)‖ * ‖coeff (m - i) f‖) * r ^ (m + 1) :=
      mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr _)
    _ = _ := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      -- Split the power between the shifted index and its complementary index.
      have hindex : m + 1 = (i + 1) + (m - i) := by
        have hi' := Finset.mem_range.mp hi
        omega
      rw [hindex, pow_add]
      ring

/-- The partial sums of the majorant series of the formal logarithmic derivative are bounded by
`T / (1 - t)`, where `T = ∑ n |aₙ| rⁿ` and `t = ∑_{n ≥ 1} |aₙ| rⁿ`. -/
private theorem sum_range_norm_coeff_logDeriv_mul_pow_succ_le (f : ℂ⟦X⟧) (hf0 : constantCoeff f = 1)
    {r : ℝ} (hr : 0 ≤ r) (hsum : Summable fun n : ℕ ↦ n * ‖coeff n f‖ * r ^ n)
    (ht : ∑' n : ℕ, ‖coeff (n + 1) f‖ * r ^ (n + 1) < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, ‖coeff m (logDeriv f)‖ * r ^ (m + 1) ≤
      (∑' n : ℕ, n * ‖coeff n f‖ * r ^ n) /
        (1 - ∑' n : ℕ, ‖coeff (n + 1) f‖ * r ^ (n + 1)) := by
  set t := ∑' n : ℕ, ‖coeff (n + 1) f‖ * r ^ (n + 1)
  set u : ℕ → ℝ := fun m ↦ ‖coeff m (logDeriv f)‖ * r ^ (m + 1)
  set c : ℕ → ℝ := fun j ↦ ‖coeff j f‖ * r ^ j with hc
  have hsum' : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖coeff (n + 1) f‖ * r ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have hc_summable : Summable fun n ↦ c (n + 1) :=
    hsum'.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by
      rw [hc, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast n.succ_pos)
  -- The first part of each recurrence step is dominated by `T`.
  have hA : ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * ‖coeff (m + 1) f‖ * r ^ (m + 1) ≤
      ∑' n : ℕ, n * ‖coeff n f‖ * r ^ n := by
    rw [hsum.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add]
    exact hsum'.sum_le_tsum _ fun n _ ↦ by positivity
  -- The convolution part is at most `t` times the partial sum itself.
  have hB : ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range m, u i * c (m - i) ≤
      t * ∑ i ∈ Finset.range N, u i := by
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm', Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_sum, mul_comm t]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
    rw [Finset.sum_Ico_eq_sum_range]
    calc
      ∑ k ∈ Finset.range (N - (i + 1)), c (i + 1 + k - i) =
          ∑ k ∈ Finset.range (N - (i + 1)), c (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          -- Reindex after removing the outer index `i`.
          have hindex : i + 1 + k - i = k + 1 := by omega
          rw [hindex]
      _ ≤ t := hc_summable.sum_le_tsum _ fun n _ ↦ by positivity
  have hU : ∑ m ∈ Finset.range N, u m ≤
      ∑' n : ℕ, n * ‖coeff n f‖ * r ^ n + t * ∑ m ∈ Finset.range N, u m := by
    calc
      ∑ m ∈ Finset.range N, u m ≤ ∑ m ∈ Finset.range N,
          (((m + 1 : ℕ) : ℝ) * ‖coeff (m + 1) f‖ * r ^ (m + 1) +
            ∑ i ∈ Finset.range m, u i * c (m - i)) :=
        Finset.sum_le_sum fun m _ ↦ norm_coeff_logDeriv_mul_pow_succ_le f hf0 hr m
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hA hB
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  linarith

/-- Under the hypotheses of `PowerSeries.tsum_norm_coeff_logDeriv_mul_pow_succ_le`, the series
`∑ m, |[Xᵐ] (f'/f)| r ^ (m + 1)` converges. -/
theorem summable_norm_coeff_logDeriv_mul_pow_succ (f : ℂ⟦X⟧) (hf0 : constantCoeff f = 1)
    {r : ℝ} (hr : 0 ≤ r) (hsum : Summable fun n : ℕ ↦ n * ‖coeff n f‖ * r ^ n)
    (ht : ∑' n : ℕ, ‖coeff (n + 1) f‖ * r ^ (n + 1) < 1) :
    Summable fun m : ℕ ↦ ‖coeff m (logDeriv f)‖ * r ^ (m + 1) :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    (sum_range_norm_coeff_logDeriv_mul_pow_succ_le f hf0 hr hsum ht)

/-- **A majorant for the coefficients of a formal logarithmic derivative.** Write `aₙ` for the
coefficients of `f`, where `a₀ = 1`, and let `r ≥ 0`. If
`T = ∑ n, n |aₙ| rⁿ` converges and `t = ∑_{n ≥ 1} |aₙ| rⁿ < 1`, then
`∑ m, |[Xᵐ] (f'/f)| r ^ (m + 1) ≤ T / (1 - t)`.

For the majorant `F(X) = ∑ |aₙ| Xⁿ` this reads `∑ m, |[Xᵐ] (X f'/f)| rᵐ ≤ r F'(r) / (2 - F(r))`.
No zero-freeness hypothesis is needed beyond `t < 1`. For a family, the bound is uniform only
when `t` is bounded uniformly below `1` and the corresponding values of `T` are controlled. -/
theorem tsum_norm_coeff_logDeriv_mul_pow_succ_le (f : ℂ⟦X⟧) (hf0 : constantCoeff f = 1)
    {r : ℝ} (hr : 0 ≤ r) (hsum : Summable fun n : ℕ ↦ n * ‖coeff n f‖ * r ^ n)
    (ht : ∑' n : ℕ, ‖coeff (n + 1) f‖ * r ^ (n + 1) < 1) :
    ∑' m : ℕ, ‖coeff m (logDeriv f)‖ * r ^ (m + 1) ≤
      (∑' n : ℕ, n * ‖coeff n f‖ * r ^ n) /
        (1 - ∑' n : ℕ, ‖coeff (n + 1) f‖ * r ^ (n + 1)) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
    (sum_range_norm_coeff_logDeriv_mul_pow_succ_le f hf0 hr hsum ht)

end PowerSeries
