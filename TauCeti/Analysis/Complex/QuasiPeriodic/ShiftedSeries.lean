/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Complex.QuasiPeriodic.Fourier
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Coefficient and tail bounds for shifted exponential series

For a real shift `r` and coefficients `a : ℤ → ℂ`, a shifted exponential series is
`∑ₙ aₙ exp(2πi(n + r)τ)`. Its terms have modulus `‖aₙ‖ exp(-2π(n + r) Im τ)`, so they are
governed by the height `Im τ`; translating `τ` by an integer multiplies the series by the
unimodular factor `exp(2πir)` to that power. Such series are the components of
vector-valued modular forms written in a basis diagonalising the translation `τ ↦ τ + 1`.

This file proves the explicit estimates that turn a bound for the function along one horizontal
line into bounds for its coefficients and for its truncation errors at greater heights:

* `TauCeti.norm_mul_cexp`: the modulus of a term.
* `TauCeti.hasSum_ite_le_exp`: the geometric sum of `exp(-ε(n + r))` over the integers `n ≥ N`.
* `TauCeti.summable_norm_mul_exp_of_summable_mul_cexp`: a series with coefficients vanishing
  below some index that converges at one point converges absolutely at every height at least
  as large.
* `TauCeti.norm_le_mul_exp_of_hasSum_mul_cexp`: if the series converges absolutely on the line
  `Im τ = y` to a function bounded by `M` on one period of that line, then
  `‖aₙ‖ ≤ M exp(2π(n + r)y)`. This is Fourier coefficient extraction in the periodic gauge
  `exp(-2πirx)`.
* `TauCeti.norm_sub_sum_Ico_mul_cexp_le`: given those coefficient bounds for the indices
  `n ≥ N`, with `N + r ≥ 0`, the series minus its finite part over `[n₀, N)` is at most
  `M exp(-2π(N + r)(h - y)) / (1 - exp(-2π(h - y)))` at every height `≥ h > y`.
* `TauCeti.tendstoUniformlyOn_sum_Ico_mul_cexp`: consequently the finite parts converge
  uniformly on every closed half-plane `Im τ ≥ h` with `h > y`.
* `TauCeti.norm_sum_mul_cexp_le`: a finite part whose coefficients, rescaled to a height `y'`,
  are bounded by `U`, is bounded on a strip `h₁ ≤ Im τ ≤ h₂` by `U` times the sum of the larger
  endpoint weights; both endpoints are needed because `n + r` may be negative.
-/

public section

open Complex Filter Finset Topology
open scoped Real

namespace TauCeti

variable {a : ℤ → ℂ} {r : ℝ}

/-- The modulus of a term of a shifted exponential series. -/
theorem norm_mul_cexp (n : ℤ) (z : ℂ) :
    ‖a n * cexp (2 * π * I * (n + r) * z)‖ = ‖a n‖ * Real.exp (-(2 * π * (n + r) * z.im)) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

/-- The geometric sum of `exp(-ε(n + r))` over the integers `n ≥ N` is
`exp(-ε(N + r)) / (1 - exp(-ε))`. -/
theorem hasSum_ite_le_exp (N : ℤ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasSum (fun n : ℤ ↦ if N ≤ n then Real.exp (-(ε * (n + r))) else 0)
      (Real.exp (-(ε * (N + r))) / (1 - Real.exp (-ε))) := by
  have hinj : Function.Injective fun m : ℕ ↦ N + (m : ℤ) := fun m₁ m₂ h ↦ by simpa using h
  rw [← hinj.hasSum_iff]
  · have hq : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hε)
    convert (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
      (Real.exp (-(ε * (N + r)))) using 1
    · funext m
      simp only [Function.comp_apply, le_add_iff_nonneg_right, Nat.cast_nonneg, ↓reduceIte]
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · rw [div_eq_mul_inv]
  · intro n hn
    rw [ite_eq_right]
    intro hNn
    exact hn ⟨(n - N).toNat, by simp only; omega⟩

/-- **Absolute convergence above a point of convergence.** If the coefficients vanish below
`n₀` and the shifted exponential series `∑ aₙ exp(2πi(n + r)τ)` converges at `τ`, then
`∑ ‖aₙ‖ exp(-2π(n + r)y)` converges at every height `y ≥ Im τ`. -/
theorem summable_norm_mul_exp_of_summable_mul_cexp {n₀ : ℤ} (ha : ∀ n < n₀, a n = 0) {τ : ℂ}
    (hτ : Summable fun n : ℤ ↦ a n * cexp (2 * π * I * (n + r) * τ)) {y : ℝ} (hy : τ.im ≤ y) :
    Summable fun n : ℤ ↦ ‖a n‖ * Real.exp (-(2 * π * (n + r) * y)) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa only [norm_mul_cexp] using hτ.norm
  obtain ⟨C, hC⟩ := hτ.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  have hε : 0 < 2 * π * (y - τ.im) := by have := Real.pi_pos; nlinarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((hasSum_ite_le_exp n₀ r hε).summable.mul_left C)
  split_ifs with hn
  · have h1 : ‖a n * cexp (2 * π * I * (n + r) * τ)‖ ≤ C := hC ⟨n, rfl⟩
    rw [norm_mul_cexp] at h1
    calc ‖a n‖ * Real.exp (-(2 * π * (n + r) * y))
        = ‖a n‖ * Real.exp (-(2 * π * (n + r) * τ.im)) *
            Real.exp (-(2 * π * (y - τ.im) * (n + r))) := by
          rw [mul_assoc ‖a n‖, ← Real.exp_add]
          congr 2
          ring
      _ ≤ C * Real.exp (-(2 * π * (y - τ.im) * (n + r))) := by gcongr
  · rw [ha n (not_le.mp hn)]
    simp

/-- Translating a shifted exponential series along a horizontal line by an integer does not
change its modulus. -/
private lemma norm_apply_add_intCast_eq {f : ℂ → ℂ} {y : ℝ}
    (hf : ∀ x : ℝ, HasSum (fun n : ℤ ↦ a n * cexp (2 * π * I * (n + r) * (x + y * I)))
      (f (x + y * I))) (x : ℝ) (m : ℤ) :
    ‖f (((x + m : ℝ) : ℂ) + y * I)‖ = ‖f (x + y * I)‖ := by
  have hterm : (fun n : ℤ ↦ a n * cexp (2 * π * I * (n + r) * (((x + m : ℝ) : ℂ) + y * I))) =
      fun n ↦ cexp (2 * π * I * r * m) * (a n * cexp (2 * π * I * (n + r) * (x + y * I))) := by
    funext n
    rw [show 2 * π * I * (n + r) * (((x + m : ℝ) : ℂ) + y * I) =
        (2 * π * I * r * m + 2 * π * I * (n + r) * (x + y * I)) + ((n * m : ℤ) : ℂ) * (2 * π * I)
        by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
    ring
  have h := (hf (x + m)).unique (hterm ▸ (hf x).mul_left (cexp (2 * π * I * r * m)))
  rw [h, norm_mul, Complex.norm_exp]
  simp

/-- **Coefficient bound from one period of a horizontal line.** Let a shifted exponential series
converge absolutely on the line `Im τ = y`, with sum `f`. If `‖f‖ ≤ M` on the points `x + iy`
with `x ∈ [c, c + 1)`, then `‖aₙ‖ ≤ M exp(2π(n + r)y)` for every `n`.

The coefficient `aₙ exp(-2π(n + r)y)` is the `n`-th Fourier coefficient of the periodic gauge
`x ↦ exp(-2πirx) f(x + iy)`, which has the same modulus as `f` and period one. -/
theorem norm_le_mul_exp_of_hasSum_mul_cexp {f : ℂ → ℂ} {y M c : ℝ}
    (hf : ∀ x : ℝ, HasSum (fun n : ℤ ↦ a n * cexp (2 * π * I * (n + r) * (x + y * I)))
      (f (x + y * I)))
    (habs : Summable fun n : ℤ ↦ ‖a n‖ * Real.exp (-(2 * π * (n + r) * y)))
    (hM : ∀ x ∈ Set.Ico c (c + 1), ‖f (x + y * I)‖ ≤ M) (n : ℤ) :
    ‖a n‖ ≤ M * Real.exp (2 * π * (n + r) * y) := by
  set b : ℤ → ℂ := fun m ↦ a m * (Real.exp (-(2 * π * (m + r) * y)) : ℂ) with hb_def
  have hbn (m : ℤ) : ‖b m‖ = ‖a m‖ * Real.exp (-(2 * π * (m + r) * y)) := by
    rw [hb_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb : Summable fun m ↦ ‖b m‖ := by simpa only [hbn] using habs
  have hcoeff := fourierCoeffOn_tsum_mul_cexp zero_lt_one hb (2 * π * I * r) n
  have hbound : ‖b n‖ ≤ M := by
    rw [← hcoeff]
    refine norm_fourierCoeffOn_le zero_lt_one (fun t _ ↦ ?_) n
    have hsum : ∑' m, b m * cexp ((2 * π * I * r + m * (2 * π * I / ((1 : ℝ) : ℂ))) * t) =
        f (t + y * I) := by
      rw [← (hf t).tsum_eq]
      refine tsum_congr fun m ↦ ?_
      rw [hb_def, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      linear_combination (-(2 * π * (m + r) * y)) * I_sq
    have hgauge : (-(2 * π * I * r * t)).re = 0 := by simp
    rw [hsum, norm_mul, Complex.norm_exp, hgauge, Real.exp_zero, one_mul,
      ← norm_apply_add_intCast_eq hf t ⌈c - t⌉]
    exact hM (t + ⌈c - t⌉)
      ⟨by linarith [Int.le_ceil (c - t)], by linarith [Int.ceil_lt_add_one (c - t)]⟩
  calc ‖a n‖ = ‖b n‖ * Real.exp (2 * π * (n + r) * y) := by
        rw [hbn, mul_assoc ‖a n‖, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ M * Real.exp (2 * π * (n + r) * y) := by gcongr

/-- **Explicit geometric tail.** Let the coefficients vanish below `n₀`, let `N + r ≥ 0`, and
let `‖aₙ‖ ≤ M exp(2π(n + r)y)` for every `n ≥ N`. If the shifted exponential series converges at
`z` to `w` and `Im z ≥ h > y`, then after removing the finite part over `[n₀, N)` the remainder
satisfies `‖w - ∑ₙ aₙ exp(2πi(n + r)z)‖ ≤ M exp(-2π(N + r)(h - y)) / (1 - exp(-2π(h - y)))`. -/
theorem norm_sub_sum_Ico_mul_cexp_le {n₀ N : ℤ} (ha : ∀ n < n₀, a n = 0) (hN : 0 ≤ N + r)
    {y h M : ℝ} (hh : y < h) (hM : ∀ n, N ≤ n → ‖a n‖ ≤ M * Real.exp (2 * π * (n + r) * y))
    {z w : ℂ} (hz : h ≤ z.im) (hw : HasSum (fun n : ℤ ↦ a n * cexp (2 * π * I * (n + r) * z)) w) :
    ‖w - ∑ n ∈ Ico n₀ N, a n * cexp (2 * π * I * (n + r) * z)‖ ≤
      M * (Real.exp (-(2 * π * (N + r) * (h - y))) / (1 - Real.exp (-(2 * π * (h - y))))) := by
  set T : ℤ → ℂ := fun n ↦ a n * cexp (2 * π * I * (n + r) * z) with hT
  have hε : 0 < 2 * π * (h - y) := by have := Real.pi_pos; nlinarith
  have hM₀ : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM N le_rfl))
    (Real.exp_pos _)
  have hfin : HasSum (fun n ↦ if n ∈ Ico n₀ N then T n else 0) (∑ n ∈ Ico n₀ N, T n) := by
    simpa only [sum_ite_mem, inter_self] using
      hasSum_sum_of_ne_finset_zero (s := Ico n₀ N) (f := fun n ↦ if n ∈ Ico n₀ N then T n else 0)
        fun n hn ↦ ite_eq_right hn
  have htail : HasSum (fun n ↦ if N ≤ n then T n else 0) (w - ∑ n ∈ Ico n₀ N, T n) := by
    convert hw.sub hfin using 1
    funext n
    by_cases hn : N ≤ n
    · rw [ite_eq_left hn, ite_eq_right (by simp [mem_Ico]; omega), sub_zero]
    · rw [ite_eq_right hn]
      by_cases hn₀ : n₀ ≤ n
      · rw [ite_eq_left (by simp [mem_Ico]; omega), sub_self]
      · rw [ite_eq_right (by simp [mem_Ico]; omega), hT]
        simp [ha n (by omega)]
  have hgeo := (hasSum_ite_le_exp N r hε).mul_left M
  refine (htail.norm_le_of_bounded hgeo fun n ↦ ?_).trans_eq ?_
  · split_ifs with hn
    · have hnr : (0 : ℝ) ≤ n + r := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [hT, norm_mul_cexp]
      calc ‖a n‖ * Real.exp (-(2 * π * (n + r) * z.im))
          ≤ M * Real.exp (2 * π * (n + r) * y) * Real.exp (-(2 * π * (n + r) * z.im)) := by
            gcongr
            exact hM n hn
        _ = M * Real.exp (-(2 * π * (n + r) * (z.im - y))) := by
            rw [mul_assoc M, ← Real.exp_add]
            congr 2
            ring
        _ ≤ M * Real.exp (-(2 * π * (h - y) * (n + r))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
              nlinarith [mul_nonneg (mul_nonneg hnr (sub_nonneg.2 hz)) Real.pi_pos.le])) hM₀
    · simp
  · rw [mul_right_comm (2 * π) (h - y)]

/-- **Uniform convergence above the coefficient height.** Let the coefficients vanish below `n₀`
and satisfy `‖aₙ‖ ≤ M exp(2π(n + r)y)`, and let the shifted exponential series sum to `F` on the
closed half-plane `Im τ ≥ h`, with `h > y`. Then its finite parts over `[n₀, N)` converge to `F`
uniformly there as `N → ∞`. -/
theorem tendstoUniformlyOn_sum_Ico_mul_cexp {n₀ : ℤ} (ha : ∀ n < n₀, a n = 0) {y h M : ℝ}
    (hh : y < h) (hM : ∀ n, ‖a n‖ ≤ M * Real.exp (2 * π * (n + r) * y)) {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, h ≤ z.im → HasSum (fun n : ℤ ↦ a n * cexp (2 * π * I * (n + r) * z)) (F z)) :
    TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Ico n₀ N, a n * cexp (2 * π * I * (n + r) * z)) F
      atTop {z | h ≤ z.im} := by
  set q := Real.exp (-(2 * π * (h - y)))
  -- the tail bound tends to zero as the cutoff grows
  have hlim : Tendsto (fun N : ℤ ↦ M * (Real.exp (-(2 * π * (N + r) * (h - y))) / (1 - q)))
      atTop (𝓝 (M * (0 / (1 - q)))) := by
    refine (Tendsto.div_const ?_ _).const_mul M
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact Tendsto.atTop_mul_const (sub_pos.2 hh) (Tendsto.const_mul_atTop (by positivity)
      (tendsto_atTop_add_const_right _ r tendsto_intCast_atTop_atTop))
  rw [zero_div, mul_zero] at hlim
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hεpos ↦ ?_
  filter_upwards [(hlim.eventually (gt_mem_nhds hεpos)),
    eventually_ge_atTop ⌈-r⌉] with N hN hNr
  intro z hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hN
  have hNr' : 0 ≤ (N : ℝ) + r := by
    have : (⌈-r⌉ : ℝ) ≤ N := by exact_mod_cast hNr
    linarith [Int.le_ceil (-r)]
  exact norm_sub_sum_Ico_mul_cexp_le ha hNr' hh (fun n _ ↦ hM n) hz (hF z hz)

/-- **Finite part on a horizontal strip.** If the coefficients of a finite part, rescaled to the
height `y'`, satisfy `‖aₙ‖ exp(-2π(n + r)y') ≤ U`, then on the strip `h₁ ≤ Im z ≤ h₂` the finite
part is at most `U` times the sum over `n` of the larger of `exp(-2π(n + r)(h₁ - y'))` and
`exp(-2π(n + r)(h₂ - y'))`. -/
theorem norm_sum_mul_cexp_le (s : Finset ℤ) {y' U h₁ h₂ : ℝ} {z : ℂ} (hz₁ : h₁ ≤ z.im)
    (hz₂ : z.im ≤ h₂) (hU : ∀ n ∈ s, ‖a n‖ * Real.exp (-(2 * π * (n + r) * y')) ≤ U) :
    ‖∑ n ∈ s, a n * cexp (2 * π * I * (n + r) * z)‖ ≤
      U * ∑ n ∈ s, max (Real.exp (-(2 * π * (n + r) * (h₁ - y'))))
        (Real.exp (-(2 * π * (n + r) * (h₂ - y')))) := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
  rw [norm_mul_cexp]
  have hUn := hU n hn
  have hU₀ : 0 ≤ U := (by positivity : (0 : ℝ) ≤ ‖a n‖ * _).trans hUn
  have hmax : Real.exp (-(2 * π * (n + r) * (z.im - y'))) ≤
      max (Real.exp (-(2 * π * (n + r) * (h₁ - y'))))
        (Real.exp (-(2 * π * (n + r) * (h₂ - y')))) := by
    rcases le_total 0 ((n : ℝ) + r) with hnr | hnr
    · exact le_max_of_le_left (Real.exp_le_exp.2 (by
        nlinarith [mul_nonneg (mul_nonneg hnr (sub_nonneg.2 hz₁)) Real.pi_pos.le]))
    · exact le_max_of_le_right (Real.exp_le_exp.2 (by
        nlinarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hnr (sub_nonpos.2 hz₂))
          Real.pi_pos.le]))
  calc ‖a n‖ * Real.exp (-(2 * π * (n + r) * z.im))
      = ‖a n‖ * Real.exp (-(2 * π * (n + r) * y')) *
          Real.exp (-(2 * π * (n + r) * (z.im - y'))) := by
        rw [mul_assoc ‖a n‖, ← Real.exp_add]
        congr 2
        ring
    _ ≤ U * max (Real.exp (-(2 * π * (n + r) * (h₁ - y'))))
          (Real.exp (-(2 * π * (n + r) * (h₂ - y')))) :=
        mul_le_mul hUn hmax (Real.exp_pos _).le hU₀

end TauCeti
