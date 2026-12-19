/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.InfinitelyDivisible.Exponent
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Second moments of infinitely divisible laws

Let `μ` be a law on `ℝ` with Lévy–Khintchine triplet `T = (b, σ², ν)` (truncation
`x * 1_{|x| ≤ 1}`). This file proves **Kolmogorov's finite-variance form**: `μ` has a finite
second moment iff `∫_{|x| > 1} x² dν < ∞`, and then the mean of `μ` is `b + ∫_{|x| > 1} x dν`
and its variance is `σ² + ∫ x² dν`.

The proof works with the exponent `ψ` of `T` alone. Its real part is
`Re ψ(t) = -(σ² t² / 2 + ∫ (1 - cos (t x)) dν)`, so `‖charFun μ t‖ = exp (Re ψ(t))`, and `μ` has
a second moment iff `1 - ‖charFun μ t‖ = O(t²)`
(`TauCeti.memLp_two_iff_isBigO_one_sub_norm_charFun`), that is iff
`∫ (1 - cos (t x)) dν = O(t²)`. Restricted to `|x| > 1`, where `ν` is finite, this is the
criterion for the finite measure `ν|_{|x| > 1}` to have a second moment. If `∫ x² dν` is finite,
then `ψ(t) = i m t + O(t²)` with `m = b + ∫_{|x| > 1} x dν`
(`TauCeti.LevyTriplet.norm_exponent_sub_le`): this gives `charFun μ` the derivative `i m` at `0`,
hence the mean, and comparing `2 (1 - Re charFun) / t²` for the centred law with `-2 Re ψ(t) / t²`
gives the variance.

## Main results

* `TauCeti.LevyTriplet.integrable_sq_iff`: the Lévy measure integrates `x²` iff it does so over
  `|x| > 1`.
* `TauCeti.LevyTriplet.norm_exponent_sub_le`: if `∫ x² dν < ∞`, then
  `‖ψ(t) - i (b + ∫_{|x| > 1} x dν) t‖ ≤ (σ² + ∫ x² dν) t² / 2`.
* `TauCeti.HasLevyTriplet.memLp_two_iff`: a law with triplet `T` has a finite second moment iff
  `∫_{|x| > 1} x² dν < ∞`.
* `TauCeti.HasLevyTriplet.integral_id`: its mean is then `b + ∫_{|x| > 1} x dν`.
* `TauCeti.HasLevyTriplet.variance_id`: its variance is then `σ² + ∫ x² dν`.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem II.6, p. 32.
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Theorem 3.9.7, p. 170.
-/

public section

open MeasureTheory ProbabilityTheory Complex Filter Topology Set Asymptotics
open scoped ENNReal NNReal

namespace TauCeti

namespace LevyTriplet

variable (T : LevyTriplet)

/-- `x ↦ 1 - cos (t x)` is integrable against every Lévy measure: it is minus the real part of
the Lévy–Khintchine integrand. -/
private theorem integrable_one_sub_cos (t : ℝ) :
    Integrable (fun x ↦ 1 - Real.cos (t * x)) T.levyMeasure := by
  refine (T.integrable_levyIntegrand t).re.neg.congr (ae_of_all _ fun x ↦ ?_)
  simp [levyIntegrand_def, ← ofReal_mul, exp_ofReal_mul_I_re]

/-- The real part of the exponent: `-Re ψ(t) = σ² t² / 2 + ∫ (1 - cos (t x)) dν`. -/
private theorem neg_re_exponent (t : ℝ) :
    -(T.exponent t).re =
      T.gaussVar * t ^ 2 / 2 + ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure := by
  have hre := integral_re (T.integrable_levyIntegrand t)
  simp only [RCLike.re_to_complex] at hre
  rw [exponent_def, add_re, ← hre, neg_add, ← integral_neg]
  simp [levyIntegrand_def, ← ofReal_mul, ← ofReal_pow, exp_ofReal_mul_I_re]

/-- `-Re ψ(t) = σ² t² / 2 + ∫ (1 - cos (t x)) dν ≥ 0`. -/
private theorem neg_re_exponent_nonneg (t : ℝ) : 0 ≤ -(T.exponent t).re := by
  rw [T.neg_re_exponent]
  have : 0 ≤ ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure :=
    integral_nonneg fun x ↦ sub_nonneg.2 (Real.cos_le_one (t * x))
  positivity

/-- `1 < |x|` exactly off the interval `[-1, 1]`. -/
private theorem mem_compl_Icc_iff {x : ℝ} : x ∈ (Icc (-1) 1)ᶜ ↔ 1 < |x| := by
  rw [mem_compl_iff, mem_Icc, ← abs_le, not_le]

/-- A Lévy measure integrates `x²` iff it integrates `x²` over `|x| > 1`: on `[-1, 1]`,
`x² = min 1 x²` is integrable against every Lévy measure. -/
theorem integrable_sq_iff :
    Integrable (fun x ↦ x ^ 2) T.levyMeasure ↔
      ∫⁻ x in (Icc (-1) 1)ᶜ, ENNReal.ofReal (x ^ 2) ∂T.levyMeasure < ∞ := by
  rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x ↦ sq_nonneg x),
    ← lt_top_iff_ne_top, ← lintegral_add_compl _ measurableSet_Icc, ENNReal.add_lt_top,
    and_iff_right_iff_imp]
  refine fun _ ↦ lt_of_le_of_lt ?_ T.lintegral_min_lt_top
  refine (setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  rw [mem_Icc, ← abs_le] at hx
  gcongr
  exact le_min (by nlinarith [sq_abs x, abs_nonneg x]) le_rfl

/-- If the Lévy measure integrates `x²`, it integrates `x` over `|x| > 1`, where `|x| ≤ x²`. -/
private theorem integrableOn_id_compl (hν : Integrable (fun x ↦ x ^ 2) T.levyMeasure) :
    IntegrableOn id (Icc (-1) 1)ᶜ T.levyMeasure := by
  refine hν.integrableOn.mono' (by fun_prop)
    ((ae_restrict_iff' measurableSet_Icc.compl).2 (ae_of_all _ fun x hx ↦ ?_))
  rw [mem_compl_Icc_iff] at hx
  rw [id, Real.norm_eq_abs, ← sq_abs]
  nlinarith

/-- **The exponent to first order.** If the Lévy measure integrates `x²`, then the exponent
`ψ` of `T` is `i m t` up to `O(t²)`, where `m = b + ∫_{|x| > 1} x dν`:
`‖ψ(t) - i m t‖ ≤ (σ² + ∫ x² dν) t² / 2`. -/
theorem norm_exponent_sub_le (hν : Integrable (fun x ↦ x ^ 2) T.levyMeasure) (t : ℝ) :
    ‖T.exponent t - (T.drift + ∫ x in (Icc (-1) 1)ᶜ, x ∂T.levyMeasure : ℝ) * t * I‖ ≤
      (T.gaussVar + ∫ x, x ^ 2 ∂T.levyMeasure) / 2 * t ^ 2 := by
  set S : Set ℝ := (Icc (-1) 1)ᶜ
  -- The integrand splits as `G x + i t x 1_S(x)` with `‖G x‖ ≤ t² x² / 2`.
  let G : ℝ → ℂ := fun x ↦ cexp (↑(t * x) * I) - (1 + ↑(t * x) * I)
  have hG (x : ℝ) : ‖G x‖ ≤ t ^ 2 / 2 * x ^ 2 := by
    have h := norm_exp_ofReal_mul_I_sub_sum_le 2 (t * x)
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat, sq_abs] at h
    calc ‖G x‖ ≤ (t * x) ^ 2 / 2 := h
      _ = t ^ 2 / 2 * x ^ 2 := by ring
  have hGi : Integrable G T.levyMeasure :=
    (hν.const_mul (t ^ 2 / 2)).mono' (by fun_prop) (ae_of_all _ hG)
  have hSi : Integrable (fun x ↦ ((S.indicator id x : ℝ) : ℂ)) T.levyMeasure :=
    ((T.integrableOn_id_compl hν).integrable_indicator measurableSet_Icc.compl).ofReal
  have hsplit (x : ℝ) :
      levyIntegrand t x = G x + (t * I) * ((S.indicator id x : ℝ) : ℂ) := by
    rw [levyIntegrand_def, Real.truncate_def, indicator_compl, Pi.sub_apply, id]
    simp only [G]
    push_cast
    ring
  have hint : ∫ x, levyIntegrand t x ∂T.levyMeasure =
      ∫ x, G x ∂T.levyMeasure + t * I * ∫ x in S, x ∂T.levyMeasure := by
    simp_rw [hsplit]
    rw [integral_add hGi (hSi.const_mul _), integral_const_mul, integral_complex_ofReal,
      integral_indicator measurableSet_Icc.compl]
    rfl
  have hle : ‖∫ x, G x ∂T.levyMeasure‖ ≤ t ^ 2 / 2 * ∫ x, x ^ 2 ∂T.levyMeasure := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hν.const_mul _) (ae_of_all _ hG)
  have heq : T.exponent t - (T.drift + ∫ x in S, x ∂T.levyMeasure : ℝ) * t * I =
      -((T.gaussVar * t ^ 2 / 2 : ℝ) : ℂ) + ∫ x, G x ∂T.levyMeasure := by
    rw [exponent_def, hint]
    push_cast
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

end LevyTriplet

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- `‖charFun μ t‖ = exp (-u)` with `u = -Re ψ(t)`. -/
private theorem HasLevyTriplet.norm_charFun_eq (h : HasLevyTriplet μ T) (t : ℝ) :
    ‖charFun μ t‖ = Real.exp (-(-(T.exponent t).re)) := by
  rw [h.charFun_eq, Complex.norm_exp, neg_neg]

/-- The direction `⇒` of `HasLevyTriplet.memLp_two_iff`. -/
private theorem HasLevyTriplet.lintegral_lt_top_of_memLp (h : HasLevyTriplet μ T)
    (hμ : MemLp id 2 μ) :
    ∫⁻ x in (Icc (-1) 1)ᶜ, ENNReal.ofReal (x ^ 2) ∂T.levyMeasure < ∞ := by
  have := h.isProbabilityMeasure
  set u : ℝ → ℝ := fun t ↦ -(T.exponent t).re
  have hc : Continuous u := (continuous_re.comp T.continuous_exponent).neg
  have hlim : Tendsto u (𝓝 0) (𝓝 0) := by simpa [u] using hc.tendsto 0
  -- `1 - exp (-u) = O(t²)`, and `u ≤ 2 (1 - exp (-u))` while `exp u ≤ 2`, so `u = O(t²)`.
  have huO : u =O[𝓝 0] fun t ↦ t ^ 2 := by
    refine IsBigO.trans (IsBigO.of_bound 2 ?_) (memLp_two_iff_isBigO_one_sub_norm_charFun.1 hμ)
    filter_upwards [hlim.eventually (gt_mem_nhds (Real.log_pos one_lt_two))] with t ht
    have h1 := Real.add_one_le_exp (u t)
    have h2 : Real.exp (u t) < 2 := (Real.exp_lt_exp.2 ht).trans_eq (Real.exp_log two_pos)
    have h3 : Real.exp (u t) * Real.exp (-u t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : Real.exp (-u t) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (T.neg_re_exponent_nonneg t))
    rw [h.norm_charFun_eq, Real.norm_of_nonneg (T.neg_re_exponent_nonneg t),
      Real.norm_of_nonneg (by linarith)]
    nlinarith [Real.exp_pos (u t), mul_le_mul_of_nonneg_right h2.le (sub_nonneg.2 h4)]
  -- The finite measure `ν|_{|x| > 1}` then has a second moment.
  set S : Set ℝ := (Icc (-1) 1)ᶜ
  have : IsFiniteMeasure (T.levyMeasure.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono fun x hx ↦ (LevyTriplet.mem_compl_Icc_iff.1 hx).le).trans_lt
      (T.measure_abs_ge_lt_top one_pos)⟩
  have hS : MemLp id 2 (T.levyMeasure.restrict S) := by
    refine memLp_two_iff_isBigO_sub_re_charFun.2 (IsBigO.trans (isBigO_of_le _ fun t ↦ ?_) huO)
    rw [measureReal_univ_sub_re_charFun, Real.norm_of_nonneg (integral_nonneg fun x ↦
      sub_nonneg.2 (Real.cos_le_one _)), Real.norm_of_nonneg (T.neg_re_exponent_nonneg t),
      T.neg_re_exponent]
    have := setIntegral_le_integral (s := S) (T.integrable_one_sub_cos t)
      (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.cos_le_one (t * x)))
    have : (0 : ℝ) ≤ T.gaussVar * t ^ 2 / 2 := by positivity
    linarith
  exact (aemeasurable_id.memLp_two_iff_lintegral_ofReal_sq_ne_top.1 hS).lt_top

/-- The direction `⇐` of `HasLevyTriplet.memLp_two_iff`. -/
private theorem HasLevyTriplet.memLp_of_lintegral_lt_top (h : HasLevyTriplet μ T)
    (hS : ∫⁻ x in (Icc (-1) 1)ᶜ, ENNReal.ofReal (x ^ 2) ∂T.levyMeasure < ∞) :
    MemLp id 2 μ := by
  have := h.isProbabilityMeasure
  have hν := T.integrable_sq_iff.2 hS
  -- `1 - exp (-u) ≤ u ≤ (σ² + ∫ x² dν) t² / 2` for `u = -Re ψ(t)`.
  refine memLp_two_iff_isBigO_one_sub_norm_charFun.2 (IsBigO.of_bound
    ((T.gaussVar + ∫ x, x ^ 2 ∂T.levyMeasure) / 2) (Eventually.of_forall fun t ↦ ?_))
  have h1 := Real.add_one_le_exp (-(-(T.exponent t).re))
  have h4 : Real.exp (-(-(T.exponent t).re)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (T.neg_re_exponent_nonneg t))
  have hJle : ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure ≤
      t ^ 2 / 2 * ∫ x, x ^ 2 ∂T.levyMeasure := by
    rw [← integral_const_mul]
    refine integral_mono (T.integrable_one_sub_cos t) (hν.const_mul _) fun x ↦ ?_
    have := Real.one_sub_sq_div_two_le_cos (x := t * x)
    dsimp only
    nlinarith
  rw [h.norm_charFun_eq, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (sq_nonneg t)]
  have := T.neg_re_exponent t
  nlinarith

/-- **Kolmogorov's finite-variance criterion.** A law with Lévy–Khintchine triplet `(b, σ², ν)`
has a finite second moment iff `∫_{|x| > 1} x² dν < ∞`. -/
theorem HasLevyTriplet.memLp_two_iff (h : HasLevyTriplet μ T) :
    MemLp id 2 μ ↔ ∫⁻ x in (Icc (-1) 1)ᶜ, ENNReal.ofReal (x ^ 2) ∂T.levyMeasure < ∞ :=
  ⟨h.lintegral_lt_top_of_memLp, h.memLp_of_lintegral_lt_top⟩

/-- **The mean of an infinitely divisible law.** A law with Lévy–Khintchine triplet
`(b, σ², ν)` and a finite second moment has mean `b + ∫_{|x| > 1} x dν`. -/
theorem HasLevyTriplet.integral_id (h : HasLevyTriplet μ T) (hμ : MemLp id 2 μ) :
    ∫ x, x ∂μ = T.drift + ∫ x in (Icc (-1) 1)ᶜ, x ∂T.levyMeasure := by
  have := h.isProbabilityMeasure
  have hν := T.integrable_sq_iff.2 (h.memLp_two_iff.1 hμ)
  set m : ℝ := T.drift + ∫ x in (Icc (-1) 1)ᶜ, x ∂T.levyMeasure
  -- The exponent has derivative `i m` at `0`, hence so has `charFun μ = exp ∘ ψ`.
  have hψ : HasDerivAt T.exponent (m * I) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine IsBigO.trans_isLittleO (IsBigO.of_bound ((T.gaussVar + ∫ x, x ^ 2 ∂T.levyMeasure) / 2)
      (Eventually.of_forall fun t ↦ ?_)) (isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
    simpa [m, T.exponent_zero, mul_comm (t : ℂ), mul_assoc, abs_of_nonneg (sq_nonneg t)] using
      T.norm_exponent_sub_le hν t
  have hφ : HasDerivAt (charFun μ) (m * I) 0 := by
    have hc := hψ.cexp
    rw [T.exponent_zero, Complex.exp_zero, one_mul] at hc
    rwa [funext h.charFun_eq]
  have hd := (hasDerivAt_charFun_zero (hμ.integrable one_le_two)).unique hφ
  rw [mul_comm, mul_left_inj' I_ne_zero] at hd
  exact_mod_cast hd

/-- If `‖z t‖ ≤ C t²` and `-2 Re (z t) / t² → L` as `t → 0` with `t ≠ 0`, then also
`2 (1 - Re (exp (z t))) / t² → L`: the two differ by at most `2 C² t²` once `C t² ≤ 1`, since
`|Re (exp w - 1 - w)| ≤ ‖w‖²` for `‖w‖ ≤ 1`. -/
private theorem tendsto_two_mul_one_sub_re_exp_div_sq {z : ℝ → ℂ} {C L : ℝ}
    (hz : ∀ t, ‖z t‖ ≤ C * t ^ 2)
    (hL : Tendsto (fun t ↦ 2 * -(z t).re / t ^ 2) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun t ↦ 2 * (1 - (cexp (z t)).re) / t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
  have hAB : Tendsto (fun t ↦ 2 * (1 - (cexp (z t)).re) / t ^ 2 - 2 * -(z t).re / t ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), C * t ^ 2 ≤ 1 := by
      have : Tendsto (fun t : ℝ ↦ C * t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).const_mul C).tendsto (0 : ℝ)
      exact this.eventually (ge_mem_nhds one_pos)
    refine squeeze_zero_norm' ?_ (by simpa using
      (((continuous_pow 2).const_mul (2 * C ^ 2)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hsmall, self_mem_nhdsWithin]
      with t ht (ht0 : t ≠ 0)
    have hzt := hz t
    have he := norm_exp_sub_one_sub_id_le (hzt.trans ht)
    have hre := abs_re_le_norm (cexp (z t) - 1 - z t)
    simp only [sub_re, one_re] at hre
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < t ^ 2),
      div_le_iff₀ (by positivity)]
    calc |2 * (1 - (cexp (z t)).re) - 2 * -(z t).re| = 2 * |(cexp (z t)).re - 1 - (z t).re| := by
          rw [show 2 * (1 - (cexp (z t)).re) - 2 * -(z t).re =
              -(2 * ((cexp (z t)).re - 1 - (z t).re)) by ring, abs_neg, abs_mul, abs_two]
      _ ≤ 2 * (C * t ^ 2) ^ 2 := by
          gcongr
          exact hre.trans (he.trans (pow_le_pow_left₀ (norm_nonneg _) hzt 2))
      _ = 2 * C ^ 2 * t ^ 2 * t ^ 2 := by ring
  simpa using hL.add hAB

/-- **The variance of an infinitely divisible law.** A law with Lévy–Khintchine triplet
`(b, σ², ν)` and a finite second moment has variance `σ² + ∫ x² dν`. -/
theorem HasLevyTriplet.variance_id (h : HasLevyTriplet μ T) (hμ : MemLp id 2 μ) :
    variance id μ = T.gaussVar + ∫ x, x ^ 2 ∂T.levyMeasure := by
  have := h.isProbabilityMeasure
  have hν := T.integrable_sq_iff.2 (h.memLp_two_iff.1 hμ)
  set m : ℝ := ∫ x, x ∂μ with hm_def
  set C : ℝ := (T.gaussVar + ∫ x, x ^ 2 ∂T.levyMeasure) / 2
  -- The centred law `μc` has characteristic function `exp z` with `z t = ψ t - i m t`.
  set μc := μ.map fun x ↦ x - m
  have hmc : AEMeasurable (fun x : ℝ ↦ x - m) μ := by fun_prop
  have hvar : variance id μ = ∫ y, y ^ 2 ∂μc := by
    rw [integral_map hmc (by fun_prop), variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, ← hm_def]
  have hμc : Integrable (fun y ↦ y ^ 2) μc :=
    ((hμ.sub (memLp_const m)).id_map : MemLp id 2 μc).integrable_sq
  set z : ℝ → ℂ := fun t ↦ T.exponent t - m * t * I
  have hz (t : ℝ) : ‖z t‖ ≤ C * t ^ 2 := by
    simpa only [z, hm_def, h.integral_id hμ] using T.norm_exponent_sub_le hν t
  have hzre (t : ℝ) : -(z t).re = T.gaussVar * t ^ 2 / 2 +
      ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure := by
    simp [z, ← T.neg_re_exponent t]
  have hchar (t : ℝ) : charFun μc t = cexp (z t) := by
    have hphase : (inner ℝ (-m) t : ℂ) * I = -(m * t) * I := by
      simp only [RCLike.inner_apply, conj_trivial, ofReal_neg, ofReal_mul]
      ring
    have hc := charFun_map_add_const (μ := μ) (-m) t
    simp only [← sub_eq_add_neg, hphase] at hc
    rw [hc, h.charFun_eq, ← Complex.exp_add]
    congr 1
    simp only [z]
    ring
  -- `A t = 2 (1 - Re (charFun μc t)) / t²` tends to the variance.
  have hA : Tendsto (fun t ↦ 2 * (1 - (charFun μc t).re) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (∫ y, y ^ 2 ∂μc)) := by
    simpa only [← probReal_univ (μ := μc), measureReal_univ_sub_re_charFun] using
      tendsto_two_mul_integral_one_sub_cos_div_sq hμc
  -- `B t = -2 Re (z t) / t²` tends to `σ² + ∫ x² dν`.
  have hB : Tendsto (fun t ↦ 2 * -(z t).re / t ^ 2) (𝓝[≠] 0)
      (𝓝 (T.gaussVar + ∫ x, x ^ 2 ∂T.levyMeasure)) := by
    refine ((tendsto_two_mul_integral_one_sub_cos_div_sq hν).const_add (T.gaussVar : ℝ)).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
    dsimp only
    rw [hzre]
    field_simp
  rw [hvar]
  refine tendsto_nhds_unique hA ?_
  simpa only [hchar] using tendsto_two_mul_one_sub_re_exp_div_sq hz hB

end TauCeti
