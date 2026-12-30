/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.MeasureTheory.Integral.TruncatedMoment
public import TauCeti.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Truncated second moments of slow variation

The *truncated second moment* of a measure `μ` on `ℝ` is `L₀ x = ∫_{[-x, x]} y² dμ`
(`TauCeti.truncSecondMoment`). By the classical criterion, a nondegenerate law lies in the domain
of attraction of the Gaussian law exactly when `L₀` is slowly varying, that is, regularly varying
with index `0`; this includes laws with infinite variance, such as the symmetric Pareto law with
`P(|ξ| > x) = x⁻²`, for which `L₀ x = 2 log x` for `x ≥ 1`.

This file proves the facts about such laws that the analysis of the Gaussian domain of attraction
uses. The first and the third are Kallenberg's Lemma 6.19.

* When `L₀` is slowly varying, the tails are negligible against it: for every `p < 2`,
  `x^{2-p} ∫_{|y| > x} |y|^p dμ / L₀ x → 0`. At `p = 0` this says
  `x² P(|ξ| > x) = o(L₀ x)`, and at `p = 1` it controls the truncated mean. This holds for every
  measure on `ℝ`, with no finiteness assumption. In particular a measure with slowly varying
  `L₀` that is finite on compact sets has absolute moments of every order `0 ≤ p < 2`.
* When `L₀` is slowly varying, the truncated moments of order `p > 2` are negligible as well:
  `x^{2-p} ∫_{[-x, x]} |y|^p dμ / L₀ x → 0`.
* Slow variation of `L₀` does not depend on the centring: every translate of a nondegenerate law
  with slowly varying truncated second moment has slowly varying truncated second moment.
* Tails of order `x⁻²` give logarithmic growth: if `μ` is finite and `x² μ {|y| > x} → c`, then
  `L₀ x / log x → 2 c`. For `c > 0`, `L₀` is therefore slowly varying.

## Main results

* `TauCeti.tendsto_tail_div_truncSecondMoment`: if `L₀` is slowly varying, then
  `x^{2-p} ∫_{|y| > x} |y|^p dμ / L₀ x → 0` for every `p < 2`.
* `TauCeti.integrable_abs_rpow_of_isRegularlyVarying_truncSecondMoment`: if `L₀` is slowly varying
  and `μ` is finite on compact sets, then `μ` has absolute moments of every order `0 ≤ p < 2`;
  `TauCeti.integrable_id_of_isRegularlyVarying_truncSecondMoment` is the finiteness of the mean.
* `TauCeti.tendsto_rpow_mul_setIntegral_Icc_div_truncSecondMoment`: if `L₀` is slowly varying, then
  `x^{2-p} ∫_{[-x, x]} |y|^p dμ / L₀ x → 0` for every `p > 2`.
* `Filter.Tendsto.truncSecondMoment_div_log`: if `μ` is finite and `x² μ {|y| > x} → c`, then
  `L₀ x / log x → 2 c`. Hence `L₀` is slowly varying if `c ≠ 0`
  (`Filter.Tendsto.isRegularlyVarying_truncSecondMoment`), and `n L₀(a n) / a n² → c` for
  `a n = √(n log n)` (`Filter.Tendsto.natCast_mul_truncSecondMoment_sqrt_mul_log_div_sq`).
* `Filter.Tendsto.atTop_of_mul_truncSecondMoment_div_sq`: for a measure on `ℤ`, the relation
  `n L₀(a n) / a n² → v ≠ 0` forces `a n → ∞`.
* `TauCeti.exists_tendsto_natCast_mul_truncSecondMoment_div_sq`: if `L₀` is slowly
  varying and `c ≥ 0`, then `n L₀(a n) / a n² → c` for some `a n > 0` with `a n → ∞`.
* `TauCeti.isRegularlyVarying_truncSecondMoment_map_sub`: if `μ` is a nondegenerate law with
  slowly varying `L₀`, the truncated second moment of the image of `μ` under `y ↦ y - c` is
  slowly varying for every `c`.

## Implementation notes

Slow variation is written `IsRegularlyVarying 0`. For the tails, choose `1 < r < 2^{2-p}`; slow
variation gives `L₀ (2 y) ≤ r L₀ y` for large `y`, hence `L₀ (2ᵏ x) ≤ rᵏ L₀ x`. On the shell
`2ᵏ x < |y| ≤ 2ᵏ⁺¹ x`, `|y|^p ≤ (2ᵏ x)^{p-2} y²`, so

  `x^{2-p} ∫_{|y| > x} |y|^p dμ / L₀ x ≤ ∑ₖ 2^{k(p-2)} (L₀ (2ᵏ⁺¹ x) - L₀ (2ᵏ x)) / L₀ x`.

Each term tends to `0` by slow variation and is at most `2^{k(p-2)} rᵏ⁺¹`, which is summable, so
the series tends to `0` by dominated convergence for series (Tannery's theorem).

For the truncated moments of order `p > 2`, split `[-x, x]` at `|y| = δ x`: the inner part of the
ratio is at most `δ^{p-2}` and the outer part at most `1 - L₀ (δ x) / L₀ x`, which tends to `0`.

For tails of order `x⁻²`, the layer-cake formula
`TauCeti.truncSecondMoment_add_sq_mul_measureReal` writes `L₀ x`, up to a bounded term, as an
integral over `[0, x]` whose integrand is `2 c / t + o(1 / t)`.

For a translate, if the second moment is finite then both truncated second moments converge to
positive limits, positive by nondegeneracy. Otherwise `L₀ → ∞`; the truncated second moment of
the translate by `c` is `∫_{[c - x, c + x]} (y² - 2 c y + c²) dμ`, where the first term lies
between `L₀ (x / 2)` and `L₀ (2 x)`, the cross term is `o(L₀ x)` by `|y| ≤ M + y² / M` with
`M = √(L₀ x)`, and the last term is bounded. In both cases the two truncated second moments have
a positive limiting ratio, and `TauCeti.IsRegularlyVarying.of_tendsto_div` concludes.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Lemma 6.19, p. 140.
-/

public section

noncomputable section

open Filter Set MeasureTheory Topology Asymptotics

open scoped ENNReal

namespace TauCeti

/-! ### Tails under slow variation -/

/-- The mass of `y²` on the shell `a < |y| ≤ b` is the increment of the truncated second
moment. -/
private theorem lintegral_shell_eq {a b : ℝ} (hab : a ≤ b)
    (hb : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ) :
    ∫⁻ y in Icc (-b) b \ Icc (-a) a, ENNReal.ofReal (y ^ 2) ∂μ =
      ENNReal.ofReal (truncSecondMoment μ b - truncSecondMoment μ a) := by
  rw [truncSecondMoment_def, truncSecondMoment_def,
    ← setIntegral_sdiff measurableSet_Icc hb (Icc_subset_Icc (neg_le_neg hab) hab),
    ofReal_integral_eq_lintegral_ofReal (hb.mono_set sdiff_subset)
      (Eventually.of_forall fun y ↦ sq_nonneg y)]

/-- On the dyadic shell `x 2ᵏ < |y|`, `|y|^p ≤ (2^{p-2})ᵏ x^{p-2} y²` for `p ≤ 2`. -/
private theorem rpow_abs_le_of_mul_two_pow_lt {p x y : ℝ} {k : ℕ} (hp : p ≤ 2) (hx : 0 < x)
    (hy : x * 2 ^ k < |y|) : |y| ^ p ≤ ((2 : ℝ) ^ (p - 2)) ^ k * x ^ (p - 2) * y ^ 2 := by
  have hy0 : 0 < |y| := (by positivity : (0 : ℝ) < x * 2 ^ k).trans hy
  have h2k : ((2 : ℝ) ^ k) ^ (p - 2) = ((2 : ℝ) ^ (p - 2)) ^ k := by
    rw [← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_mul_natCast zero_le_two, mul_comm]
  calc |y| ^ p = |y| ^ (p - 2) * |y| ^ (2 : ℝ) := by rw [← Real.rpow_add hy0]; ring_nf
    _ ≤ (x * 2 ^ k) ^ (p - 2) * |y| ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hy.le
          (by linarith)) (by positivity)
    _ = ((2 : ℝ) ^ (p - 2)) ^ k * x ^ (p - 2) * y ^ 2 := by
        rw [Real.mul_rpow hx.le (by positivity), h2k, Real.rpow_two, sq_abs]
        ring

/-- The dyadic-shell bound
`x^{2-p} ∫_{|y| > x} |y|^p dμ ≤ ∑ₖ (2^{p-2})ᵏ (L₀ (x 2ᵏ⁺¹) - L₀ (x 2ᵏ))` for `x > 0`, `p ≤ 2`. -/
private theorem ofReal_rpow_mul_lintegral_tail_le {p x : ℝ} (hp : p ≤ 2) (hx : 0 < x)
    (hpos : ∀ k : ℕ, 0 < truncSecondMoment μ (x * 2 ^ k)) :
    ENNReal.ofReal (x ^ (2 - p)) * ∫⁻ y in {y | x < |y|}, ENNReal.ofReal (|y| ^ p) ∂μ ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (p - 2)) ^ k *
        (truncSecondMoment μ (x * 2 ^ (k + 1)) - truncSecondMoment μ (x * 2 ^ k))) := by
  set L := truncSecondMoment μ
  set q : ℝ := 2 ^ (p - 2)
  have hmono (k : ℕ) : x * 2 ^ k ≤ x * 2 ^ (k + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two k.le_succ) hx.le
  have hcover : {y : ℝ | x < |y|} ⊆ ⋃ k : ℕ,
      Icc (-(x * 2 ^ (k + 1))) (x * 2 ^ (k + 1)) \ Icc (-(x * 2 ^ k)) (x * 2 ^ k) := by
    intro y (hy : x < |y|)
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (div_pos (hx.trans hy) hx) one_lt_two
    rw [lt_div_iff₀ hx, mul_comm] at hn1
    rw [div_le_iff₀ hx, mul_comm] at hn2
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := by
      refine Int.eq_ofNat_of_zero_le (Int.lt_add_one_iff.1 ?_)
      by_contra! hn
      have : (2 : ℝ) ^ (n + 1) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hn
      nlinarith
    rw [zpow_natCast] at hn1
    rw [← Nat.cast_succ, zpow_natCast] at hn2
    exact mem_iUnion.2 ⟨k, abs_le.1 hn2, fun h ↦ hn1.not_ge (abs_le.2 h)⟩
  have hshell (k : ℕ) : ∫⁻ y in Icc (-(x * 2 ^ (k + 1))) (x * 2 ^ (k + 1)) \
        Icc (-(x * 2 ^ k)) (x * 2 ^ k), ENNReal.ofReal (|y| ^ p) ∂μ ≤
      ENNReal.ofReal (q ^ k * x ^ (p - 2)) *
        ENNReal.ofReal (L (x * 2 ^ (k + 1)) - L (x * 2 ^ k)) := by
    rw [← lintegral_shell_eq (hmono k)
        (integrableOn_sq_Icc_of_truncSecondMoment_pos (hpos (k + 1))),
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun y hy ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (rpow_abs_le_of_mul_two_pow_lt hp hx ?_)
    exact lt_of_not_ge fun h ↦ hy.2 (abs_le.1 h)
  have hxx : x ^ (2 - p) * x ^ (p - 2) = 1 := by
    rw [← Real.rpow_add hx]; norm_num
  calc ENNReal.ofReal (x ^ (2 - p)) * ∫⁻ y in {y | x < |y|}, ENNReal.ofReal (|y| ^ p) ∂μ
      ≤ ENNReal.ofReal (x ^ (2 - p)) * ∑' k : ℕ, ENNReal.ofReal (q ^ k * x ^ (p - 2)) *
          ENNReal.ofReal (L (x * 2 ^ (k + 1)) - L (x * 2 ^ k)) := by
        gcongr
        exact (lintegral_mono_set hcover).trans
          ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell))
    _ = ∑' k : ℕ, ENNReal.ofReal (q ^ k * (L (x * 2 ^ (k + 1)) - L (x * 2 ^ k))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        linear_combination (q ^ k * (L (x * 2 ^ (k + 1)) - L (x * 2 ^ k))) * hxx

/-- For a slowly varying truncated second moment `L₀` and `0 ≤ q < 1`, the series
`∑ₖ qᵏ (L₀ (x 2ᵏ⁺¹) - L₀ (x 2ᵏ)) / L₀ x` tends to `0`: each term does, and the terms are
dominated by `r (q r)ᵏ` for some `r > 1` with `q r < 1`. -/
private theorem tendsto_tsum_ofReal_increment_div
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun x ↦ (∑' k : ℕ, ENNReal.ofReal (q ^ k *
      (truncSecondMoment μ (x * 2 ^ (k + 1)) - truncSecondMoment μ (x * 2 ^ k)))) /
        ENNReal.ofReal (truncSecondMoment μ x)) atTop (𝓝 0) := by
  set L := truncSecondMoment μ
  have hr1 : 1 < 2 / (1 + q) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hqr : q * (2 / (1 + q)) < 1 := by rw [mul_div_assoc', div_lt_one (by linarith)]; linarith
  set f : ℝ → ℕ → ℝ := fun x k ↦ q ^ k * ((L (x * 2 ^ (k + 1)) - L (x * 2 ^ k)) / L x)
  have hfb : ∀ᶠ x in atTop, 0 < L x ∧ ∀ k, 0 ≤ f x k ∧
      f x k ≤ 2 / (1 + q) * (q * (2 / (1 + q))) ^ k := by
    filter_upwards [hL.eventually_le_pow_mul one_le_two (by rwa [Real.rpow_zero]),
      eventually_ge_atTop 0] with x ⟨hposk, hpow⟩ hx
    have hLx : 0 < L x := by simpa using hposk 0
    refine ⟨hLx, fun k ↦ ⟨?_, ?_⟩⟩
    · have := truncSecondMoment_le_of_integrableOn
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two k.le_succ) hx)
        (integrableOn_sq_Icc_of_truncSecondMoment_pos (hposk (k + 1)))
      exact mul_nonneg (pow_nonneg hq0 k) (div_nonneg (sub_nonneg.2 this) hLx.le)
    calc f x k ≤ q ^ k * (L (x * 2 ^ (k + 1)) / L x) := by
          simp only [f]
          gcongr
          exact sub_le_self _ (truncSecondMoment_nonneg μ _)
      _ ≤ q ^ k * (2 / (1 + q)) ^ (k + 1) := by
          gcongr
          exact (div_le_iff₀ hLx).2 (hpow (k + 1))
      _ = 2 / (1 + q) * (q * (2 / (1 + q))) ^ k := by ring
  have hsum := (summable_geometric_of_lt_one (by positivity) hqr).mul_left (2 / (1 + q))
  have hf : Tendsto (fun x ↦ ∑' k, f x k) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := f) (g := fun _ ↦ (0 : ℝ))
      hsum (fun k ↦ ?_) ?_
    · simpa using this
    · have h1 := hL.tendsto_div (2 ^ (k + 1)) (by positivity)
      have h2 := hL.tendsto_div (2 ^ k) (by positivity)
      rw [Real.rpow_zero] at h1 h2
      have := (h1.sub h2).const_mul (q ^ k)
      rw [sub_self, mul_zero] at this
      exact this.congr fun x ↦ by simp only [f, sub_div]
    · filter_upwards [hfb] with x hx k
      rw [Real.norm_of_nonneg (hx.2 k).1]
      exact (hx.2 k).2
  have h0 : Tendsto (fun x ↦ ENNReal.ofReal (∑' k, f x k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hf
  refine h0.congr' ?_
  filter_upwards [hfb] with x hx
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hx.2 k).1)
    (hsum.of_nonneg_of_le (fun k ↦ (hx.2 k).1) (fun k ↦ (hx.2 k).2)), div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hx.1, mul_div_assoc]

/-- **Tails under a slowly varying truncated second moment.** If the truncated second moment
`L₀` of `μ` is slowly varying, then `x^{2-p} ∫_{|y| > x} |y|^p dμ = o(L₀ x)` for every `p < 2`.
At `p = 0` this is `x² μ {|y| > x} = o(L₀ x)`. -/
theorem tendsto_tail_div_truncSecondMoment
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) {p : ℝ} (hp : p < 2) :
    Tendsto (fun x ↦ ENNReal.ofReal (x ^ (2 - p)) *
        (∫⁻ y in {y | x < |y|}, ENNReal.ofReal (|y| ^ p) ∂μ) /
          ENNReal.ofReal (truncSecondMoment μ x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tsum_ofReal_increment_div hL (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : p - 2 < 0)))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hL.eventually_le_pow_mul one_le_two
      (by rw [Real.rpow_zero]; exact one_lt_two), eventually_gt_atTop 0] with x hx hx0
  exact ENNReal.div_le_div_right (ofReal_rpow_mul_lintegral_tail_le hp.le hx0 hx.1) _

/-- **Moments under slow variation.** A measure, finite on compact sets, whose truncated second
moment is slowly varying has finite absolute moments of every order `0 ≤ p < 2`. -/
theorem integrable_abs_rpow_of_isRegularlyVarying_truncSecondMoment [IsFiniteMeasureOnCompacts μ]
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 2) :
    Integrable (fun y ↦ |y| ^ p) μ := by
  have hlim := (tendsto_tail_div_truncSecondMoment hL hp).eventually_lt_const zero_lt_one
  obtain ⟨x, hx, hx0⟩ := (hlim.and (eventually_gt_atTop 0)).exists
  have hc : {y : ℝ | x < |y|}ᶜ = Icc (-x) x := by ext; simp [abs_le]
  have hcont : Continuous fun y : ℝ ↦ |y| ^ p := continuous_abs.rpow_const fun _ ↦ .inr hp0
  rw [← integrableOn_univ, ← union_compl_self {y : ℝ | x < |y|}, hc]
  refine .union ⟨hcont.aestronglyMeasurable, ?_⟩ hcont.integrableOn_Icc
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ by positivity), lt_top_iff_ne_top]
  intro htop
  simp [htop, ENNReal.mul_top, Real.rpow_pos_of_pos hx0, ENNReal.top_div] at hx

/-- **The mean under slow variation.** A measure, finite on compact sets, whose truncated second
moment is slowly varying has a finite first moment. -/
theorem integrable_id_of_isRegularlyVarying_truncSecondMoment [IsFiniteMeasureOnCompacts μ]
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) : Integrable (fun x ↦ x) μ := by
  refine (integrable_norm_iff (by fun_prop)).1 ?_
  simpa using integrable_abs_rpow_of_isRegularlyVarying_truncSecondMoment hL zero_le_one one_lt_two

/-! ### Truncated moments of order above two -/

/-- Splitting `[-x, x]` at `|y| = x δ` bounds the truncated moment of order `p ≥ 2` by
`x^{p-2} (δ^{p-2} L₀ x + (L₀ x - L₀ (x δ)))`. -/
private theorem setIntegral_Icc_rpow_abs_le {p x δ : ℝ} (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hsq : IntegrableOn (fun y ↦ y ^ 2) (Icc (-x) x) μ) :
    ∫ y in Icc (-x) x, |y| ^ p ∂μ ≤ x ^ (p - 2) * (δ ^ (p - 2) * truncSecondMoment μ x +
      (truncSecondMoment μ x - truncSecondMoment μ (x * δ))) := by
  rcases lt_or_ge x 0 with hx | hx
  · have h0 : truncSecondMoment μ (x * δ) = 0 := by
      rcases (mul_nonpos_of_nonpos_of_nonneg hx.le hδ).lt_or_eq with h | h
      · exact truncSecondMoment_of_neg μ h
      · simp [h, truncSecondMoment_def]
    simp [h0, truncSecondMoment_of_neg μ hx, Icc_eq_empty (by linarith : ¬ -x ≤ x)]
  have hxδ : x * δ ≤ x := mul_le_of_le_one_right hx hδ1
  have hsub : Icc (-(x * δ)) (x * δ) ⊆ Icc (-x) x := Icc_subset_Icc (neg_le_neg hxδ) hxδ
  have hint : IntegrableOn (fun y ↦ |y| ^ p) (Icc (-x) x) μ :=
    (hsq.const_mul (x ^ (p - 2))).mono' (by fun_prop : Measurable _).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (by positivity), ← sq_abs y, ← Real.rpow_two]
        exact Real.rpow_le_rpow_sub_mul_rpow_of_le (abs_nonneg y) (abs_le.2 hy) hp
          (by linarith))
  -- On a part `s ⊆ t` of the window where `|y| ≤ b`, `∫_s |y|^p dμ ≤ b^{p-2} ∫_t y² dμ`.
  have hpart {s t : Set ℝ} {b : ℝ} (hb : 0 ≤ b) (hs : MeasurableSet s) (hst : s ⊆ t)
      (ht : t ⊆ Icc (-x) x) (hsb : ∀ y ∈ s, |y| ≤ b) :
      ∫ y in s, |y| ^ p ∂μ ≤ b ^ (p - 2) * ∫ y in t, y ^ 2 ∂μ := by
    have h := TauCeti.MeasureTheory.setIntegral_rpow_le_rpow_mul_setIntegral_rpow (ν := μ)
      (w := fun y ↦ |y|) hb hst hp (by linarith) (.of_forall fun y ↦ abs_nonneg y)
      (by simpa only [Real.rpow_two, sq_abs] using hsq.mono_set ht)
      ((ae_restrict_mem hs).mono hsb)
    simpa only [Real.rpow_two, sq_abs] using h
  have hcore := hpart (by positivity) measurableSet_Icc hsub subset_rfl fun y ↦ abs_le.2
  have hshell := hpart hx (measurableSet_Icc.diff measurableSet_Icc) subset_rfl
    (sdiff_subset (t := Icc (-(x * δ)) (x * δ))) fun y hy ↦ abs_le.2 hy.1
  rw [setIntegral_sdiff measurableSet_Icc hsq hsub] at hshell
  rw [← truncSecondMoment_def] at hcore
  rw [← truncSecondMoment_def, ← truncSecondMoment_def] at hshell
  rw [← integral_inter_add_sdiff measurableSet_Icc hint, inter_eq_right.2 hsub, mul_add,
    ← mul_assoc, ← Real.mul_rpow hx hδ]
  exact add_le_add hcore hshell

/-- **Truncated moments of order above two.** If the truncated second moment `L₀` of `μ` is slowly
varying, then `x^{2-p} ∫_{[-x, x]} |y|^p dμ = o(L₀ x)` for every `p > 2`. -/
theorem tendsto_rpow_mul_setIntegral_Icc_div_truncSecondMoment
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) {p : ℝ} (hp : 2 < p) :
    Tendsto (fun x ↦ x ^ (2 - p) * (∫ y in Icc (-x) x, |y| ^ p ∂μ) / truncSecondMoment μ x)
      atTop (𝓝 0) := by
  have hbound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∀ᶠ x in atTop,
      x ^ (2 - p) * (∫ y in Icc (-x) x, |y| ^ p ∂μ) / truncSecondMoment μ x ≤
        δ ^ (p - 2) + (1 - truncSecondMoment μ (x * δ) / truncSecondMoment μ x) := by
    filter_upwards [hL.eventually_pos, eventually_gt_atTop 0] with x hLx hx
    have hxx : x ^ (2 - p) * x ^ (p - 2) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    have hle := mul_le_mul_of_nonneg_left (setIntegral_Icc_rpow_abs_le hp.le hδ.le hδ1
      (integrableOn_sq_Icc_of_truncSecondMoment_pos hLx)) (Real.rpow_nonneg hx.le (2 - p))
    rw [← mul_assoc, hxx, one_mul] at hle
    rw [div_le_iff₀ hLx, add_mul, sub_mul, div_mul_cancel₀ _ hLx.ne', one_mul]
    exact hle
  rw [tendsto_order]
  refine ⟨fun a ha ↦ (eventually_ge_atTop 0).mono fun x hx ↦ ha.trans_le ?_, fun ε hε ↦ ?_⟩
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg hx _)
      (integral_nonneg fun y ↦ by positivity)) (truncSecondMoment_nonneg μ x)
  · have hδ := tendsto_rpow_nhdsGT_zero (sub_pos.2 hp)
    obtain ⟨δ, hδε, hδ0, hδ1⟩ := ((hδ.eventually_lt_const hε).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
    have hlim := ((hL.tendsto_div δ hδ0).const_sub 1).const_add (δ ^ (p - 2))
    rw [Real.rpow_zero, sub_self, add_zero] at hlim
    filter_upwards [hbound hδ0 hδ1, hlim.eventually_lt_const hδε] with x hx hx'
    exact hx.trans_lt hx'

/-! ### Tails of order `x⁻²` -/

/-- **Tails of order `x⁻²`.** If `x² μ {|y| > x} → c` for a finite measure `μ`, then
`L₀ x / log x → 2 c`. For `c > 0` the second moment is therefore infinite and `L₀` is slowly
varying. -/
theorem _root_.Filter.Tendsto.truncSecondMoment_div_log [IsFiniteMeasure μ] {c : ℝ}
    (h : Tendsto (fun x ↦ x ^ 2 * μ.real {y | x < |y|}) atTop (𝓝 c)) :
    Tendsto (fun x ↦ truncSecondMoment μ x / Real.log x) atTop (𝓝 (2 * c)) := by
  have hlog := Real.tendsto_log_atTop
  have hanti : Antitone fun t : ℝ ↦ μ.real {y : ℝ | t < |y|} := fun s t hst ↦
    measureReal_mono fun y (hy : t < |y|) ↦ hst.trans_lt hy
  have hint (a b : ℝ) : IntervalIntegrable (fun t ↦ 2 * t * μ.real {y | t < |y|}) volume a b :=
    hanti.intervalIntegrable.continuousOn_mul (by fun_prop)
  -- The integrand of the layer-cake formula is `2 c / t` up to `o(1 / t)`.
  have ho : (fun t ↦ 2 * t * μ.real {y | t < |y|} - 2 * c * t⁻¹) =o[atTop] fun t : ℝ ↦ t⁻¹ := by
    rw [isLittleO_iff_tendsto' ((eventually_gt_atTop 0).mono fun t ht h0 ↦
      absurd h0 (inv_ne_zero ht.ne'))]
    have := (h.const_mul 2).sub_const (2 * c)
    rw [sub_self] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
    field_simp
  have hI := (ho.intervalIntegral_inv (a := 1)).tendsto_div_nhds_zero
  have hc := (tendsto_const_nhds (x := ∫ t in 0..1, 2 * t * μ.real {y | t < |y|})).sub h
  have hlim := (hI.add_const (2 * c)).add (hc.div_atTop hlog)
  rw [zero_add, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := one_pos.trans hx
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hsub : ∫ t in 1..x, (2 * t * μ.real {y | t < |y|} - 2 * c * t⁻¹) =
      (∫ t in 1..x, 2 * t * μ.real {y | t < |y|}) - 2 * c * Real.log x := by
    rw [intervalIntegral.integral_sub (hint 1 x), intervalIntegral.integral_const_mul,
      integral_inv_of_pos one_pos hx0, div_one]
    exact (intervalIntegrable_inv_iff.2 (.inr (by simp [hx.le]))).const_mul _
  have hcake := truncSecondMoment_add_sq_mul_measureReal μ x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 x)] at hcake
  rw [hsub]
  field_simp
  linarith

/-- If `x² μ {|y| > x} → c ≠ 0` for a finite measure `μ`, then `L₀` is slowly varying. For `c = 0`
this can fail: the zero measure has `L₀ = 0`, which is not eventually positive. -/
theorem _root_.Filter.Tendsto.isRegularlyVarying_truncSecondMoment [IsFiniteMeasure μ] {c : ℝ}
    (h : Tendsto (fun x ↦ x ^ 2 * μ.real {y | x < |y|}) atTop (𝓝 c)) (hc : c ≠ 0) :
    IsRegularlyVarying 0 (truncSecondMoment μ) := by
  have hc0 : 0 < c := hc.lt_of_le' (ge_of_tendsto' h fun x ↦ by positivity)
  exact isRegularlyVarying_log.of_tendsto_div h.truncSecondMoment_div_log (by positivity)

/-- **Norming constants for tails of order `x⁻²`.** If `x² μ {|y| > x} → c` for a finite measure
`μ`, then `a n = √(n log n)` satisfies `n L₀(a n) / a n² → c`. The constant `c` may be `0`. -/
theorem _root_.Filter.Tendsto.natCast_mul_truncSecondMoment_sqrt_mul_log_div_sq [IsFiniteMeasure μ]
    {c : ℝ} (h : Tendsto (fun x ↦ x ^ 2 * μ.real {y | x < |y|}) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ n * truncSecondMoment μ √(n * Real.log n) / √(n * Real.log n) ^ 2) atTop
      (𝓝 c) := by
  have ha : Tendsto (fun n : ℕ ↦ √(n * Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_mul_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `n L₀(a n) / a n² = (L₀(a n) / log (a n)) (log (a n) / log n) → 2 c / 2`.
  have hlim := (h.truncSecondMoment_div_log.comp ha).mul
    (Real.tendsto_log_sqrt_mul_log_div_log.comp tendsto_natCast_atTop_atTop)
  rw [show 2 * c * (1 / 2) = c by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ha.eventually_gt_atTop 1] with n hn han
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg n)),
    div_mul_div_cancel₀ (Real.log_pos han).ne', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hn.ne')]

/-! ### Norming constants of integer laws -/

/-- The truncated second moments about `m` of a measure on `ℤ`, at levels `x ≤ M`, take finitely
many values. -/
private theorem finite_image_truncSecondMoment_map_intCast_sub (ν : Measure ℤ) (m M : ℝ) :
    (truncSecondMoment (ν.map fun k : ℤ ↦ (k : ℝ) - m) '' Iic M).Finite := by
  have hg : Measurable fun k : ℤ ↦ (k : ℝ) - m := measurable_of_countable _
  have hfin : {k : ℤ | (k : ℝ) - m ∈ Icc (-M) M}.Finite := by
    refine (finite_Icc ⌈m - M⌉ ⌊m + M⌋).subset fun k hk ↦ ?_
    rw [mem_ofPred_eq, mem_Icc] at hk
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  refine (hfin.finite_subsets.image fun s ↦ ∫ k in s, ((k : ℝ) - m) ^ 2 ∂ν).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨{k : ℤ | (k : ℝ) - m ∈ Icc (-x) x}, fun k hk ↦ ?_, ?_⟩
  · exact Icc_subset_Icc (neg_le_neg hx) hx hk
  · rw [truncSecondMoment_def, setIntegral_map measurableSet_Icc (by fun_prop) hg.aemeasurable]
    rfl

/-- **Norming constants of a measure on `ℤ` tend to infinity.** For the truncated second moment `L₀`
about any `m` of a measure on `ℤ`, the relation `n L₀(a n) / a n² → v ≠ 0` forces `a n → ∞`. The
measure need not be finite, and `a` is an arbitrary real sequence. -/
theorem _root_.Filter.Tendsto.atTop_of_mul_truncSecondMoment_div_sq {ν : Measure ℤ}
    {m v : ℝ} {a : ℕ → ℝ}
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment (ν.map fun k : ℤ ↦ (k : ℝ) - m) (a n) /
      a n ^ 2) atTop (𝓝 v)) (hv : v ≠ 0) : Tendsto a atTop atTop := by
  replace hv : 0 < v := hv.lt_of_le' <| ge_of_tendsto' hav fun n ↦
    div_nonneg (mul_nonneg n.cast_nonneg (truncSecondMoment_nonneg _ _)) (sq_nonneg _)
  -- On bounded levels `L₀` takes finitely many values, so its positive values are bounded below.
  refine tendsto_atTop.2 fun M ↦ ?_
  set L := truncSecondMoment (ν.map fun k : ℤ ↦ (k : ℝ) - m)
  have hfin := (finite_image_truncSecondMoment_map_intCast_sub ν m M).subset
    (sdiff_subset (t := {0}))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl 0 (by simp)
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * v * M ^ 2 / ε)
  filter_upwards [hav.eventually_const_lt hv, hav.eventually_lt_const (by linarith : v < 2 * v),
    hlarge] with n hpos hlt hn
  by_contra! hM
  have ha0 : a n ≠ 0 := fun h ↦ by simp [h] at hpos
  have hsq : 0 < a n ^ 2 := by positivity
  have hL0 : L (a n) ≠ 0 := fun h ↦ by simp [h] at hpos
  have han : 0 ≤ a n := by
    by_contra! h
    exact hL0 (truncSecondMoment_of_neg _ h)
  have hLε : ε ≤ L (a n) := by
    by_contra! h
    exact hball (by simpa [abs_of_nonneg (truncSecondMoment_nonneg _ _)] using h)
      ⟨⟨a n, hM.le, rfl⟩, hL0⟩
  rw [div_lt_iff₀ hsq] at hlt
  rw [div_lt_iff₀ hε] at hn
  have h1 : a n ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ han hM.le 2
  nlinarith [mul_le_mul_of_nonneg_left hLε (Nat.cast_nonneg (α := ℝ) n)]

/-! ### Norming constants -/

/-- If `L₀`, the truncated second moment of `μ`, is slowly varying, then
`x² μ {|y| > x} / L₀ x → 0`. -/
private theorem tendsto_sq_mul_measureReal_div
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) :
    Tendsto (fun x ↦ x ^ 2 * μ.real {y | x < |y|} / truncSecondMoment μ x) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_tail_div_truncSecondMoment hL two_pos)
  rw [ENNReal.toReal_zero] at h
  refine h.congr' ?_
  filter_upwards with x
  simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_div, truncSecondMoment_nonneg,
    ENNReal.toReal_ofReal, sq_nonneg]

/-- For `x > 0`, if `y²` is integrable on `[-x, x]` and `μ {|y| > x}` is finite, then
`min 1 (y / x)²` is integrable with integral `L₀ x / x² + μ {|y| > x}`, where `L₀` is the truncated
second moment of `μ`. -/
private theorem integrable_min_one_div_sq_and_integral_eq {x : ℝ} (hx : 0 < x)
    (hsq : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-x) x) μ) (htail : μ {y | x < |y|} ≠ ∞) :
    Integrable (fun y ↦ min 1 ((y / x) ^ 2)) μ ∧
      ∫ y, min 1 ((y / x) ^ 2) ∂μ = truncSecondMoment μ x / x ^ 2 + μ.real {y | x < |y|} := by
  have hms : MeasurableSet {y : ℝ | x < |y|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hpt : (fun y ↦ min 1 ((y / x) ^ 2)) = fun y ↦ (Icc (-x) x).indicator (· ^ 2) y / x ^ 2 +
      {y : ℝ | x < |y|}.indicator (fun _ ↦ 1) y := by
    ext y
    rw [div_pow]
    rcases le_or_gt |y| x with hy | hy
    · rw [indicator_of_mem (abs_le.1 hy), indicator_of_notMem (s := {y : ℝ | x < |y|}) hy.not_gt,
        add_zero, min_eq_right]
      exact div_le_one_of_le₀ (sq_le_sq.2 (by rwa [abs_of_pos hx])) (sq_nonneg x)
    · rw [indicator_of_notMem (fun h ↦ hy.not_ge (abs_le.2 h)),
        indicator_of_mem (s := {y : ℝ | x < |y|}) hy, zero_div, zero_add, min_eq_left]
      exact (one_le_div (by positivity)).2 (sq_le_sq.2 (by rw [abs_of_pos hx]; exact hy.le))
  have h1 := (hsq.integrable_indicator measurableSet_Icc).div_const (x ^ 2)
  have h2 : Integrable ({y : ℝ | x < |y|}.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrableOn_const htail).integrable_indicator hms
  rw [hpt]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_div, integral_indicator measurableSet_Icc,
    ← truncSecondMoment_def, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one]

/-- If the truncated second moment `L₀` of `μ` is slowly varying, then `L₀ x / x²` is asymptotic to
a nonincreasing function that is regularly varying with index `-2`. -/
private theorem exists_antitone_isRegularlyVarying
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) :
    ∃ U : ℝ → ℝ, Antitone U ∧ IsRegularlyVarying (-2) U ∧
      Tendsto (fun x ↦ U x / (truncSecondMoment μ x / x ^ 2)) atTop (𝓝 1) := by
  -- beyond some `x₀` the truncated second moments are positive and the tails are finite
  have htail : ∀ᶠ x in atTop, μ {y | x < |y|} ≠ ∞ := by
    filter_upwards [(tendsto_tail_div_truncSecondMoment hL two_pos).eventually_ne
      ENNReal.zero_ne_top, eventually_gt_atTop 0] with x hx hx0 htop
    have hmul : ENNReal.ofReal (x ^ 2) * ∞ = ∞ :=
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'
    exact hx (by simp [htop, hmul])
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hL.eventually_pos.and (htail.and (eventually_gt_atTop 0)))
  have hmin {x : ℝ} (hx : x₀ ≤ x) := integrable_min_one_div_sq_and_integral_eq (μ := μ)
    (hx₀ x hx).2.2 (integrableOn_sq_Icc_of_truncSecondMoment_pos (hx₀ x hx).1) (hx₀ x hx).2.1
  have hratio : Tendsto (fun x ↦ (∫ y, min 1 ((y / max x x₀) ^ 2) ∂μ) /
      (truncSecondMoment μ x / x ^ 2)) atTop (𝓝 1) := by
    have h := (tendsto_sq_mul_measureReal_div hL).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    obtain ⟨hLx, -, hx0⟩ := hx₀ x hx
    rw [max_eq_left hx, (hmin hx).2]
    field_simp
  refine ⟨fun x ↦ ∫ y, min 1 ((y / max x x₀) ^ 2) ∂μ, fun x x' hxx' ↦
    integral_mono (hmin (le_max_right _ _)).1 (hmin (le_max_right _ _)).1 fun y ↦ ?_, ?_, hratio⟩
  · have : 0 < max x x₀ := (hx₀ _ (le_max_right _ _)).2.2
    simp only [div_pow]
    gcongr
  · have h := (isRegularlyVarying_rpow (-2)).mul hL
    rw [add_zero] at h
    refine h.of_tendsto_div (hratio.congr' ?_) one_pos
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, Real.rpow_two, inv_mul_eq_div]

/-- **Norming constants for a slowly varying truncated second moment.** If the truncated second
moment `L₀` of a measure on `ℝ` is slowly varying and `c ≥ 0`, then there are `a n > 0` with
`a n → ∞` and `n L₀(a n) / a n² → c`. -/
theorem exists_tendsto_natCast_mul_truncSecondMoment_div_sq
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n : ℕ ↦ n * truncSecondMoment μ (a n) / a n ^ 2) atTop (𝓝 c) := by
  obtain ⟨U, hanti, hUrv, hratio⟩ := exists_antitone_isRegularlyVarying hL
  obtain ⟨A, hA0, hA⟩ := hUrv.exists_tendsto_mul_comp hanti (by norm_num)
  have hAtop : Tendsto A atTop atTop := hUrv.tendsto_atTop_of_tendsto_mul hanti tendsto_id hA
  have hlim : Tendsto (fun t ↦ t * (truncSecondMoment μ (A t) / A t ^ 2)) atTop (𝓝 1) := by
    have h := hA.div (hratio.comp hAtop) one_ne_zero
    rw [div_one] at h
    refine h.congr fun t ↦ ?_
    simp only [Pi.div_apply, Function.comp_apply]
    rw [div_div_eq_mul_div, mul_right_comm,
      mul_div_cancel_right₀ _ (hUrv.pos_of_antitone hanti _).ne']
  -- take `a n = A (r n)` with `r n → ∞` and `n / r n → c`
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      Tendsto (fun n : ℕ ↦ n / r n) atTop (𝓝 c) := by
    rcases hc.eq_or_lt with rfl | hc
    · refine ⟨fun n ↦ (n : ℝ) ^ 2,
        (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop, ?_⟩
      refine (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ ?_
      rcases eq_or_ne (n : ℝ) 0 with hn | hn
      · simp [hn]
      · field_simp
    · refine ⟨fun n ↦ n / c, tendsto_natCast_atTop_atTop.atTop_div_const hc, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      field_simp
  refine ⟨fun n ↦ A (r n), fun n ↦ hA0 _, hAtop.comp hr, ?_⟩
  have h := hrc.mul (hlim.comp hr)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually_ne_atTop 0] with n hn
  rw [Function.comp_apply, ← mul_assoc, div_mul_cancel₀ _ hn, mul_div_assoc]

/-! ### Translates -/

/-- With finite second moment, the truncated second moments of a nondegenerate law and of its
translate converge to positive limits, so their ratio has a positive limit. -/
private theorem exists_tendsto_truncSecondMoment_map_sub_div_of_ne_top [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ ∞) (c : ℝ) :
    ∃ k > 0, Tendsto (fun x ↦ truncSecondMoment (μ.map (· - c)) x / truncSecondMoment μ x)
      atTop (𝓝 k) := by
  have hB : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ.map (· - c)) =
      ∫⁻ y, ENNReal.ofReal ((y - c) ^ 2) ∂μ :=
    lintegral_map (by fun_prop) (by fun_prop)
  -- A nondegenerate law has positive second moment about every point.
  have hA0 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ 0 := fun h ↦
    hμ (isDegenerate_iff.2 ⟨0, lintegral_ofReal_sub_sq_eq_zero_iff.1 (by simpa using h)⟩)
  have hB0 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ.map (· - c)) ≠ 0 := fun h ↦
    hμ (isDegenerate_iff.2 ⟨c, lintegral_ofReal_sub_sq_eq_zero_iff.1 (hB ▸ h)⟩)
  have hBtop : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ.map (· - c)) ≠ ∞ := by
    rw [hB]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal 2 * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ +
      ENNReal.ofReal (2 * c ^ 2) * μ univ) (by finiteness) ?_
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const, ← lintegral_add_right _
      measurable_const]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (y + c)])
  exact ⟨_, div_pos (ENNReal.toReal_pos hB0 hBtop) (ENNReal.toReal_pos hA0 h2),
    (tendsto_truncSecondMoment_of_lintegral_ne_top hBtop).div
      (tendsto_truncSecondMoment_of_lintegral_ne_top h2) (ENNReal.toReal_pos hA0 h2).ne'⟩

/-- For a slowly varying truncated second moment `L₀`, the mass of `y²` on the shifted window
`[c - x, c + x]` is asymptotic to `L₀ x`: the window lies between `[-x / 2, x / 2]` and
`[-2 x, 2 x]`. -/
private theorem tendsto_setIntegral_sq_Icc_sub_add_div [IsFiniteMeasureOnCompacts μ]
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) (c : ℝ) :
    Tendsto (fun x ↦ (∫ y in Icc (c - x) (c + x), y ^ 2 ∂μ) / truncSecondMoment μ x) atTop
      (𝓝 1) := by
  have h1 := hL.tendsto_div 2⁻¹ (by norm_num)
  have h2 := hL.tendsto_div 2 two_pos
  rw [Real.rpow_zero] at h1 h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
  filter_upwards [hL.eventually_pos, eventually_ge_atTop (2 * |c|)] with x hx hxc <;>
  refine div_le_div_of_nonneg_right ?_ hx.le <;>
  rw [truncSecondMoment_def] <;>
  refine setIntegral_mono_set ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc)
    (Eventually.of_forall fun y ↦ sq_nonneg y) (Eventually.of_forall fun y hy ↦ ?_) <;>
  obtain ⟨hy1, hy2⟩ := hy <;>
  constructor <;> linarith [neg_abs_le c, le_abs_self c]

/-- Shifting the window changes the truncated second moment by at most
`(2 |c| M + c²) μ(ℝ) + (2 |c| / M) ∫_{[c - x, c + x]} y² dμ`, for every `M > 0`: the integrand
changes by `c² - 2 c y`, and `|y| ≤ M + y² / M`. -/
private theorem norm_truncSecondMoment_map_sub_sub_le [IsFiniteMeasure μ] {M : ℝ} (hM : 0 < M)
    (c x : ℝ) :
    ‖truncSecondMoment (μ.map (· - c)) x - ∫ y in Icc (c - x) (c + x), y ^ 2 ∂μ‖ ≤
      (2 * |c| * M + c ^ 2) * μ.real univ +
        2 * |c| / M * ∫ y in Icc (c - x) (c + x), y ^ 2 ∂μ := by
  rw [truncSecondMoment_map_sub, ← integral_sub ((by fun_prop : Continuous fun y : ℝ ↦
    (y - c) ^ 2).integrableOn_Icc) ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc)]
  refine (norm_integral_le_of_norm_le ((by fun_prop : Continuous fun y : ℝ ↦
    2 * |c| * M + c ^ 2 + 2 * |c| / M * y ^ 2).integrableOn_Icc)
    (Eventually.of_forall fun y ↦ ?_)).trans ?_
  · have hy : |y| ≤ M + y ^ 2 / M := by
      have : M + y ^ 2 / M - |y| = ((|y| - M) ^ 2 + M * |y|) / M := by
        rw [← sq_abs y]
        field_simp
        ring
      nlinarith [div_nonneg (add_nonneg (sq_nonneg (|y| - M)) (mul_nonneg hM.le (abs_nonneg y)))
        hM.le]
    rw [Real.norm_eq_abs, show (y - c) ^ 2 - y ^ 2 = c ^ 2 - 2 * c * y by ring]
    calc |c ^ 2 - 2 * c * y| ≤ c ^ 2 + 2 * |c| * |y| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg c), abs_mul, abs_mul, abs_two]
      _ ≤ c ^ 2 + 2 * |c| * (M + y ^ 2 / M) := by gcongr
      _ = 2 * |c| * M + c ^ 2 + 2 * |c| / M * y ^ 2 := by ring
  · rw [integral_add (integrable_const _)
        (((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc).const_mul _),
      setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm (μ.real _)]
    gcongr
    exacts [measure_ne_top μ univ, subset_univ _]

/-- With infinite second moment, the truncated second moment of a translate is asymptotic to that
of the law: the shift changes `∫_{[-x, x]} y² dμ` by a lower-order amount. -/
private theorem tendsto_truncSecondMoment_map_sub_div_of_eq_top [IsFiniteMeasure μ]
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ))
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) (c : ℝ) :
    Tendsto (fun x ↦ truncSecondMoment (μ.map (· - c)) x / truncSecondMoment μ x) atTop
      (𝓝 1) := by
  have hLtop := tendsto_truncSecondMoment_atTop h2
  have hAlim := tendsto_setIntegral_sq_Icc_sub_add_div hL c
  have hbound {M : ℝ} (hM : 0 < M) (x : ℝ) := norm_truncSecondMoment_map_sub_sub_le (μ := μ) hM c x
  set L := truncSecondMoment μ
  set A : ℝ → ℝ := fun x ↦ ∫ y in Icc (c - x) (c + x), y ^ 2 ∂μ
  set m := μ.real univ
  -- The difference of the two truncated second moments is `o(L x)`, by the bound with
  -- `M = √(L x)`.
  have hdiff : Tendsto (fun x ↦ (truncSecondMoment (μ.map (· - c)) x - A x) / L x) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun x ↦ (2 * |c| * m + 2 * |c| * (A x / L x)) * (√(L x))⁻¹ +
        c ^ 2 * m * (L x)⁻¹) atTop (𝓝 0) := by
      have hs := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hLtop)
      have hi := tendsto_inv_atTop_zero.comp hLtop
      simpa only [Function.comp_def, mul_one, mul_zero, add_zero] using
        (((tendsto_const_nhds (x := 2 * |c| * m)).add (hAlim.const_mul (2 * |c|))).mul hs).add
        (hi.const_mul (c ^ 2 * m))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hLtop.eventually_gt_atTop 0] with x hx
    have hM : 0 < √(L x) := Real.sqrt_pos.2 hx
    rw [norm_div, Real.norm_of_nonneg hx.le]
    refine (div_le_div_of_nonneg_right (hbound hM x) hx.le).trans_eq ?_
    have hLM : L x = √(L x) * √(L x) := (Real.mul_self_sqrt hx.le).symm
    set s := √(L x)
    rw [hLM]
    field_simp
    ring
  have hC := hAlim.add hdiff
  rw [add_zero] at hC
  exact hC.congr fun x ↦ by rw [← add_div, add_sub_cancel]

/-- **Translates of laws with slowly varying truncated second moment.** If `μ` is a nondegenerate
law whose truncated second moment is slowly varying, then so is the truncated second moment of
its image under `y ↦ y - c`, for every `c`. -/
theorem isRegularlyVarying_truncSecondMoment_map_sub [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) (c : ℝ) :
    IsRegularlyVarying 0 (truncSecondMoment (μ.map (· - c))) := by
  by_cases h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞
  · exact hL.of_tendsto_div (tendsto_truncSecondMoment_map_sub_div_of_eq_top hL h2 c) one_pos
  · obtain ⟨k, hk, hlim⟩ := exists_tendsto_truncSecondMoment_map_sub_div_of_ne_top hμ h2 c
    exact hL.of_tendsto_div hlim hk

end TauCeti
