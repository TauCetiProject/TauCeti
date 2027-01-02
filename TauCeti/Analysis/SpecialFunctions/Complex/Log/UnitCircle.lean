/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.AbelLimit
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.EqOne
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.UnitCircle
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Taylor
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# The logarithmic series on the closed unit disc

Mathlib's `Complex.hasSum_taylorSeries_neg_log` sums `∑ zⁿ / n` to `-log (1 - z)` on the open
unit disc. This file extends the identity to every `z ≠ 1` of the closed unit disc. On the unit
circle the series converges only conditionally, so the statement is a limit of the ordered
partial sums. Its proof combines Dirichlet's test, which gives convergence, with Abel's limit
theorem, which identifies the limit with the radial limit of `-log (1 - r z)`.

At `z = exp (θ i)` with `0 < θ < 2π`, the imaginary part gives the sawtooth series used to
evaluate the Hurwitz and Dirichlet L-functions at `s = 0`. The real part gives the cosine series.
Differentiating the remainder along `t² z` bounds the errors in both evaluations.
The angular sums use `Real.sum_range_exp_mul_I_pow_div` to write the terms over `Icc 1 N`.

## Main results

* `Complex.tendsto_sum_range_taylorSeries_neg_log`: the partial sums of `∑ zⁿ / n` tend to
  `-log (1 - z)` for `‖z‖ ≤ 1` and `z ≠ 1`.
* `Complex.log_one_sub_exp_ofReal_mul_I`: the value
  `log (1 - exp (θ i)) = log (2 sin (θ / 2)) + (θ - π) i / 2` for `0 < θ < 2π`.
* `Real.tendsto_sum_Icc_sin_mul_div`: the sawtooth series
  `∑_{n=1}^N sin (n θ) / n → (π - θ) / 2` for `0 < θ < 2π`, using the argument
  `Complex.arg_one_sub_exp_mul_I` of `1 - exp (θ i)`.
* `Real.tendsto_sum_Icc_cos_mul_div`: the cosine series `∑ cos (n θ) / n → -log (2 sin (θ / 2))`
  for every angle with `exp (θ i) ≠ 1`, using `Real.re_log_one_sub_exp_ofReal_mul_I`.
* `Complex.norm_sum_range_pow_div_natCast_add_le`: a bound on finite blocks of the logarithmic
  series. The radial argument gives the sharper tail bound
  `Complex.norm_neg_log_one_sub_sub_sum_range_le` on the
  closed unit disc away from `1`.
  For `0 < θ < 2π` and `z = exp (θ i)`, the sine and cosine sums through `N` have errors at most
  `1 / ((2 * N + 1) * sin (θ / 2))`
  (`Real.abs_sub_sum_Icc_sin_mul_div_le`, `Real.abs_sub_sum_Icc_cos_mul_div_le`).
-/

public section

open Filter Finset
open scoped Topology Real

namespace Complex

/-- **The logarithmic series on the closed unit disc.** For `‖z‖ ≤ 1` and `z ≠ 1`, the ordered
partial sums of `∑ zⁿ / n` tend to `-log (1 - z)`. On the open disc the series converges
absolutely (`Complex.hasSum_taylorSeries_neg_log`); on the unit circle only this ordered limit
holds. -/
theorem tendsto_sum_range_taylorSeries_neg_log {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, z ^ i / i) atTop (𝓝 (-log (1 - z))) := by
  -- the shifted terms `f i = zⁱ⁺¹ / (i + 1)`
  set f : ℕ → ℂ := fun i ↦ z ^ (i + 1) / (i + 1) with hf
  -- Dirichlet's test: the shifted partial sums converge to some `l`
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n ↦ ∑ i ∈ range n, f i) atTop (𝓝 l) := by
    refine cauchySeq_tendsto_of_complete ?_
    have hanti : Antitone fun i : ℕ ↦ (1 : ℝ) / (i + 1) := fun a b hab ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
    have h0 : Tendsto (fun i : ℕ ↦ (1 : ℝ) / (i + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    -- the shifted geometric partial sums `∑ zⁱ⁺¹ = (∑ zⁱ) z` stay bounded
    have hbdd (n : ℕ) : ‖∑ i ∈ range n, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
      simp_rw [pow_succ, ← sum_mul, norm_mul]
      calc _ ≤ 2 / ‖z - 1‖ * 1 := by gcongr; exact TauCeti.norm_geom_sum_le hz hz1 n
        _ = 2 / ‖z - 1‖ := mul_one _
    convert hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded h0 hbdd using 3 with n i
    simp [hf, div_eq_inv_mul, Complex.real_smul]
  -- Abel's theorem identifies `l` with the radial limit of `-log (1 - r z) / r`
  have habel := tendsto_tsum_powerSeries_nhdsWithin_lt hl
  have hradial : Tendsto (fun r : ℂ ↦ ∑' n, f n * r ^ n) ((𝓝[<] (1 : ℝ)).map ofReal)
      (𝓝 (-log (1 - z))) := by
    rw [tendsto_map'_iff]
    have hcont : ContinuousAt (fun r : ℝ ↦ -log (1 - (r : ℂ) * z) / r) 1 := by
      have hslit : 1 - ((1 : ℝ) : ℂ) * z ∈ slitPlane := by
        simpa using mem_slitPlane_iff.mpr (Or.inl (re_one_sub_pos hz hz1))
      refine ContinuousAt.div ?_ (by fun_prop) (by simp)
      exact (ContinuousAt.comp (g := log) (f := fun r : ℝ ↦ 1 - (r : ℂ) * z) (x := 1)
        (continuousAt_clog hslit) (by fun_prop)).neg
    have hlim : Tendsto (fun r : ℝ ↦ -log (1 - (r : ℂ) * z) / r) (𝓝[<] 1)
        (𝓝 (-log (1 - z))) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hrz : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
      calc r * ‖z‖ ≤ r * 1 := by gcongr; exact hr.1.le
        _ < 1 := by linarith [hr.2]
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    have hsum := (hasSum_taylorSeries_neg_log' hrz).div_const (r : ℂ)
    rw [← hsum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [hf, mul_pow, pow_succ]
    field_simp
  have hl' : l = -log (1 - z) := tendsto_nhds_unique habel hradial
  -- undo the shift by one; the term at `0` vanishes
  rw [← hl', ← tendsto_add_atTop_iff_nat 1]
  refine hl.congr fun n ↦ ?_
  rw [sum_range_succ']
  simp [hf]

/-- A finite block of the logarithmic series starting at index `N + 1` is bounded in norm by
`2 * ‖z‖ ^ (N + 1) / (‖z - 1‖ * (N + 1))` on the closed unit disc away from `1`. -/
theorem norm_sum_range_pow_div_natCast_add_le (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (N H : ℕ) :
    ‖∑ i ∈ range H, z ^ (N + 1 + i) / (↑(N + 1 + i) : ℂ)‖ ≤
      2 * ‖z‖ ^ (N + 1) / (‖z - 1‖ * (N + 1)) := by
  have hprefix (k : ℕ) : ‖∑ i ∈ range k, z ^ (N + 1 + i)‖ ≤
      ‖z‖ ^ (N + 1) * (2 / ‖z - 1‖) := by
    simp only [pow_add z (N + 1), ← mul_sum, norm_mul, norm_pow]
    gcongr
    exact TauCeti.norm_geom_sum_le hz hz1 k
  have hw (i j : ℕ) (hij : i ≤ j) :
      (↑(N + 1 + j) : ℝ)⁻¹ ≤ (↑(N + 1 + i) : ℝ)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast Nat.add_le_add_left hij (N + 1)
  have hweighted := TauCeti.norm_sum_range_smul_le_of_antitoneOn (n := H)
    (w := fun i ↦ (↑(N + 1 + i) : ℝ)⁻¹) (fun k _ ↦ hprefix k)
    (fun i _ j _ hij ↦ hw i j hij) (by positivity)
  have hrhs :
      ‖z‖ ^ (N + 1) * (2 / ‖z - 1‖) * (↑(N + 1 + 0) : ℝ)⁻¹ =
        2 * ‖z‖ ^ (N + 1) / (‖z - 1‖ * (N + 1)) := by grind
  rw [← hrhs]
  simpa only [real_smul, ofReal_inv, ofReal_natCast, div_eq_inv_mul] using hweighted

/-- For `z` in the closed unit disc and `0 ≤ t ≤ 1`, the distance from `t² z` to `1` is
at least `t` times the distance from `z` to `1`. -/
theorem mul_norm_sub_one_le_norm_one_sub_sq_mul {z : ℂ} (hz : ‖z‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t * ‖z - 1‖ ≤ ‖1 - (↑(t ^ 2) : ℂ) * z‖ := by
  have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (↑t * z) ↑t
  rw [conj_ofReal, ← mul_assoc, ← sq, ← ofReal_pow, ← mul_sub_one] at h
  simp only [norm_mul, norm_real, Real.norm_of_nonneg ht.1] at h
  have htz := (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← sub_nonneg, h]
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (mul_nonneg ht.1 (norm_nonneg z)) htz))
    (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2))

/-- On the closed unit disc away from `1`, the error in the logarithmic series through
degree `N` is at most `2 ‖z‖^(N+1) / ((2N+1) ‖z-1‖)`. -/
theorem norm_neg_log_one_sub_sub_sum_range_le (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (N : ℕ) :
    ‖-log (1 - z) - ∑ n ∈ range (N + 1), z ^ n / n‖ ≤
      2 * ‖z‖ ^ (N + 1) / (‖z - 1‖ * (2 * N + 1)) := by
  -- Along t²z the factor t in the derivative cancels the loss in the chord bound.
  let f (t : ℝ) := (↑(t ^ 2) : ℂ) * z
  have hs (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 1 - f t ∈ slitPlane :=
    one_sub_ofReal_mul_mem_slitPlane (mem_slitPlane_iff.mpr (.inl (re_one_sub_pos hz hz1)))
      ⟨sq_nonneg t, pow_le_one₀ ht.1 ht.2⟩
  have hf (t : ℝ) : HasDerivAt f (↑(2 * t) * z) t := by
    simpa [f] using (hasDerivAt_pow 2 t).ofReal_comp.mul_const z
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      HasDerivAt (fun u ↦ -(log (1 - f u) - logTaylor (N + 1) (-f u)))
        (↑(2 * t) * z * f t ^ N / (1 - f t)) t := by
    have h := hasDerivAt_log_sub_logTaylor N (z := -f t) (by simpa [sub_eq_add_neg] using hs t ht)
    simpa only [Function.comp_def, neg_neg, mul_neg, sub_eq_add_neg, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using (h.comp t (hf t).fun_neg).fun_neg
  let c := 2 * ‖z‖ ^ (N + 1) / ‖z - 1‖
  have hb (t : ℝ) : HasDerivAt (fun u : ℝ ↦ c * u ^ (2 * N + 1) / (2 * N + 1))
      (c * t ^ (2 * N)) t := by
    convert ((hasDerivAt_pow (2 * N + 1) t).const_mul c).div_const (2 * (N : ℝ) + 1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [f, logTaylor_at_zero]) hb
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(↑(2 * t) * z) * f t ^ N / (1 - f t)‖ ≤ c * t ^ (2 * N) := by
    intro t ht
    have ht₀ := ht.1
    have hpos := norm_pos_iff.mpr (slitPlane_ne_zero (hs t (Set.Ico_subset_Icc_self ht)))
    rw [norm_div, div_le_iff₀ hpos]
    simp only [f, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * t)]
    calc
      _ = c * t ^ (2 * N) * (t * ‖z - 1‖) := by
        dsimp only [c]
        rw [pow_mul, pow_succ ‖z‖, mul_pow]
        field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_norm_sub_one_le_norm_one_sub_sq_mul hz (Set.Ico_subset_Icc_self ht)) (by
          dsimp [c]; positivity)
  rw [sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, div_zero, add_zero,
    ← neg_logTaylor_succ_neg_eq_sum, neg_sub_neg]
  simpa [f, c, div_div, neg_sub] using h hbound (Set.right_mem_Icc.mpr zero_le_one)

/-- For `0 < θ < 2π`, the principal logarithm of `1 - exp (θ i) = 2 sin (θ / 2) exp ((θ - π) i / 2)`
is `log (2 sin (θ / 2)) + (θ - π) i / 2`. -/
theorem log_one_sub_exp_ofReal_mul_I {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) :
    log (1 - exp (θ * I)) = (Real.log (2 * Real.sin (θ / 2)) : ℂ) + (θ - π) / 2 * I := by
  refine Complex.ext ?_ ?_
  · simp [Real.re_log_one_sub_exp_ofReal_mul_I]
  · simp [log_im, arg_one_sub_exp_mul_I hθ]

end Complex

namespace Real

/-- The exponential partial sums converge to the logarithmic value when `exp (θ i) ≠ 1`. -/
private theorem tendsto_sum_Icc_exp_mul_I_div {θ : ℝ}
    (hθ : Complex.exp (θ * Complex.I) ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, Complex.exp (((n : ℝ) * θ) * Complex.I) / (n : ℂ))
      atTop (𝓝 (-Complex.log (1 - Complex.exp (θ * Complex.I)))) := by
  have h := Complex.tendsto_sum_range_taylorSeries_neg_log
    (by rw [Complex.norm_exp_ofReal_mul_I]) hθ
  simpa only [Function.comp_def, θ.sum_range_exp_mul_I_pow_div] using
    h.comp (tendsto_add_atTop_nat 1)

/-- For `0 < θ < 2π`, the imaginary part of `-log (1 - exp (θ i))` is the sawtooth value. -/
private theorem neg_log_one_sub_exp_mul_I_im {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) :
    (-Complex.log (1 - Complex.exp (θ * Complex.I))).im = (π - θ) / 2 := by
  rw [Complex.neg_im, Complex.log_im, Complex.arg_one_sub_exp_mul_I hθ, neg_div', neg_sub]

/-- **The sawtooth series.** For `0 < θ < 2π`, the ordered partial sums of `∑ sin (n θ) / n`
tend to `(π - θ) / 2`. -/
theorem tendsto_sum_Icc_sin_mul_div {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, sin (n * θ) / n) atTop (𝓝 ((π - θ) / 2)) := by
  simpa only [Function.comp_def, im_sum_Icc_exp_mul_I_div, neg_log_one_sub_exp_mul_I_im hθ] using
    (Complex.continuous_im.tendsto _).comp
      (tendsto_sum_Icc_exp_mul_I_div (TauCeti.exp_ofReal_mul_I_ne_one_of_mem_Ioo hθ))

/-- **The logarithmic cosine series.** For `exp (θ i) ≠ 1`, the ordered partial sums of
`∑ cos (n θ) / n` tend to `-log (2 sin (θ / 2))`. -/
theorem tendsto_sum_Icc_cos_mul_div (θ : ℝ) (hθ : Complex.exp (θ * Complex.I) ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, cos (n * θ) / n) atTop
      (𝓝 (-log (2 * sin (θ / 2)))) := by
  simpa only [Function.comp_def, re_sum_Icc_exp_mul_I_div, Complex.neg_re,
    θ.re_log_one_sub_exp_ofReal_mul_I] using
    (Complex.continuous_re.tendsto _).comp (tendsto_sum_Icc_exp_mul_I_div hθ)

private theorem norm_neg_log_one_sub_exp_sub_sum_Icc_le {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π))
    (N : ℕ) :
    ‖-Complex.log (1 - Complex.exp (θ * Complex.I)) -
      ∑ n ∈ Icc 1 N, Complex.exp (((n : ℝ) * θ) * Complex.I) / (n : ℂ)‖ ≤
      1 / ((2 * N + 1) * sin (θ / 2)) := by
  have h := (Complex.exp (θ * Complex.I)).norm_neg_log_one_sub_sub_sum_range_le
    (by rw [Complex.norm_exp_ofReal_mul_I]) (TauCeti.exp_ofReal_mul_I_ne_one_of_mem_Ioo hθ) N
  rw [θ.sum_range_exp_mul_I_pow_div,
    TauCeti.norm_exp_ofReal_mul_I_sub_one_of_mem_Icc (Set.Ioo_subset_Icc_self hθ),
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one] at h
  convert h using 1
  field_simp

/-- The error after the first `N` terms of the sawtooth series is at most
`1 / ((2 * N + 1) * sin (θ / 2))` when `0 < θ < 2π`. This improves the `N + 1` denominator in
Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Lemma 4. -/
theorem abs_sub_sum_Icc_sin_mul_div_le (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2 * π)) (N : ℕ) :
    |(π - θ) / 2 - ∑ n ∈ Icc 1 N, sin (n * θ) / n| ≤
      1 / ((2 * N + 1) * sin (θ / 2)) := by
  simpa only [Complex.sub_im, im_sum_Icc_exp_mul_I_div, neg_log_one_sub_exp_mul_I_im hθ] using
    (Complex.abs_im_le_norm _).trans (norm_neg_log_one_sub_exp_sub_sum_Icc_le hθ N)

/-- The error after the first `N` terms of the logarithmic cosine series is at most
`1 / ((2 * N + 1) * sin (θ / 2))` when `0 < θ < 2π`. -/
theorem abs_sub_sum_Icc_cos_mul_div_le (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2 * π)) (N : ℕ) :
    |-log (2 * sin (θ / 2)) - ∑ n ∈ Icc 1 N, cos (n * θ) / n| ≤
      1 / ((2 * N + 1) * sin (θ / 2)) := by
  simpa only [Complex.sub_re, Complex.neg_re, θ.re_log_one_sub_exp_ofReal_mul_I,
    re_sum_Icc_exp_mul_I_div] using
    (Complex.abs_re_le_norm _).trans (norm_neg_log_one_sub_exp_sub_sum_Icc_le hθ N)

end Real
