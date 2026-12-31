/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.InfinitelyDivisible.LevyTriplet
public import TauCeti.Data.Real.Truncation
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation

/-!
# The Lévy–Khintchine exponent of a triplet

For a Lévy–Khintchine triplet `T = (b, σ², ν)` with truncation `x * 1_{|x| ≤ 1}`, the
Lévy–Khintchine exponent is
`ψ(t) = i b t - σ² t² / 2 + ∫ (e^{itx} - 1 - i t x 1_{|x| ≤ 1}) dν(x)`,
and a law `μ` on `ℝ` has triplet `T` when its characteristic function is `exp ∘ ψ`.

The integrand `levyIntegrand t x = e^{itx} - 1 - i t x 1_{|x| ≤ 1}`, written with the truncation
`Real.truncate 1 x = x 1_{|x| ≤ 1}`, is at most
`(t² / 2 + 2) min 1 x²` in norm: on `|x| ≤ 1` it is the second-order Taylor remainder of
`e^{itx}`, at most `t² x² / 2`, and on `|x| > 1` it is `e^{itx} - 1`, at most `2`. Hence it is
integrable against every measure that integrates `min 1 x²`, in particular against the Lévy
measure of a triplet, and the exponent is continuous by dominated convergence.

## Main definitions

* `TauCeti.levyIntegrand t x`: the integrand `e^{itx} - 1 - i t x 1_{|x| ≤ 1}`.
* `TauCeti.LevyTriplet.exponent T t`: the Lévy–Khintchine exponent `ψ(t)` of `T`.
* `TauCeti.HasLevyTriplet μ T`: `charFun μ t = exp (ψ(t))` for every `t`.

## Main results

* `TauCeti.norm_levyIntegrand_le`: `‖levyIntegrand t x‖ ≤ (t² / 2 + 2) min 1 x²`.
* `TauCeti.integrable_levyIntegrand`: the integrand is integrable against every measure
  integrating `min 1 x²`, and `TauCeti.LevyTriplet.integrable_levyIntegrand` against the Lévy
  measure of a triplet.
* `TauCeti.integrable_cexp_ofReal_mul_I_sub_one_sub`: the untruncated remainder
  `e^{itx} - 1 - itx` is integrable against every measure integrating `x²`.
* `TauCeti.lintegral_min_one_sq_lt_top_of_integrable_min_one`: a measure that integrates
  `min 1 x` integrates `min 1 x²`.
* `TauCeti.tendsto_sq_mul_measureReal_abs_gt`: `r² ν {x | r < |x|} → 0` as `r → 0+`, for every
  measure integrating `min 1 x²`.
* `TauCeti.LevyTriplet.pos_of_le_measureReal_abs_gt` and
  `TauCeti.LevyTriplet.lt_two_of_le_measureReal_abs_gt`: if the tail `ν {y | x < |y|}` of a Lévy
  measure is at least `c x ^ (-α)`, with `c > 0`, then `0 < α` if this holds for large `x`, and
  `α < 2` if it holds for small `x`.
* `TauCeti.LevyTriplet.exponent_zero`, `TauCeti.LevyTriplet.exponent_neg`,
  `TauCeti.LevyTriplet.continuous_exponent`: `ψ(0) = 0`, `ψ(-t) = conj ψ(t)`, and `ψ` is
  continuous.
* `TauCeti.LevyTriplet.norm_exponent_le`: `‖ψ(t)‖ ≤ C (1 + t²)`, with an explicit `C`.
* `MeasureTheory.Measure.charFun_ne_cexp_neg_mul_exponent`: if `t > 0` and `Re ψ(u) < 0`, then
  `exp (-t ψ(u))` is not a value at `u` of the characteristic function of a probability measure.
* `TauCeti.LevyTriplet.exponent_smul`: the exponent of `c • T` is `c` times the exponent of `T`.
* `TauCeti.LevyTriplet.zero_exponent`, `TauCeti.LevyTriplet.exponent_add`: the exponent of the zero
  triplet is `0`, and the exponent of `T + S` is the sum of the exponents.
* `TauCeti.LevyTriplet.exponent_eq_of_integrable_truncate`: when the Lévy measure integrates
  `x 1_{|x| ≤ 1}`, the truncation term of the exponent integrates separately.
* `TauCeti.LevyTriplet.gaussVar_mul_sq_div_two_le_neg_re_exponent`: `σ² u² / 2 ≤ -Re ψ(u)`.
* `TauCeti.LevyTriplet.re_exponent_le_of_le`: a measure `ρ` below the Lévy measure gives
  `Re ψ(t) ≤ Re (charFun ρ t) - ρ(ℝ)`.
* `TauCeti.LevyTriplet.integrable_truncate_levyMeasure`: a finite Lévy measure integrates
  `x 1_{|x| ≤ 1}`.
* `TauCeti.LevyTriplet.exponent_eq_of_isFiniteMeasure`: for a finite Lévy measure, the exponent
  with the truncation term integrated separately.
* `TauCeti.LevyTriplet.exponent_restrict_one_lt_abs_add`: the exponent of `T` is that of `T` with
  its Lévy measure restricted to `{x | 1 < |x|}`, plus `∫_{|x| ≤ 1} (e^{itx} - 1 - itx) dν`.
* `TauCeti.HasLevyTriplet.isProbabilityMeasure`: a measure with a triplet is a probability
  measure.
* `TauCeti.HasLevyTriplet.measure_eq`: a triplet determines its law.
* `TauCeti.HasLevyTriplet.conv`, `TauCeti.HasLevyTriplet.map_add`: triplets add under convolution,
  hence under sums of independent random variables.

The integrand bound, the integrability and the properties of the exponent, except for its growth
bound `TauCeti.LevyTriplet.norm_exponent_le`, are adapted from the `lean-CKMA` project
(https://github.com/bjbraams/lean-CKMA), file
`CKMA/Probability/InfinitelyDivisible/Exponent.lean`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Corollary 7.6,
  p. 151: the source of the truncation `1_{|x| ≤ 1}` used here.
* A. Klenke, *Probability Theory*, 2nd ed., Springer, 2014, Definition 16.16 and Theorem 16.17.
  Klenke truncates with `1_{|x| < 1}`; the two drifts differ by `∫_{|x| = 1} x dν`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The Lévy–Khintchine integrand `e^{itx} - 1 - i t x 1_{|x| ≤ 1}` at frequency `t` and jump
size `x`, with the truncation `Real.truncate 1 x = x 1_{|x| ≤ 1}`. -/
def levyIntegrand (t x : ℝ) : ℂ :=
  cexp (t * x * I) - 1 - (t : ℂ) * (Real.truncate 1 x : ℂ) * I

/-- Unfolding `levyIntegrand`. -/
theorem levyIntegrand_def (t x : ℝ) :
    levyIntegrand t x = cexp (t * x * I) - 1 - (t : ℂ) * (Real.truncate 1 x : ℂ) * I :=
  (rfl)

/-- The truncation term does not affect the real part of the Lévy–Khintchine integrand. -/
@[simp]
theorem re_levyIntegrand (t x : ℝ) :
    (levyIntegrand t x).re = Real.cos (t * x) - 1 := by
  simp [levyIntegrand_def, ← ofReal_mul, exp_ofReal_mul_I_re]

/-- The Lévy–Khintchine integrand vanishes at frequency `0`. -/
@[simp]
theorem levyIntegrand_zero_left (x : ℝ) : levyIntegrand 0 x = 0 := by
  simp [levyIntegrand_def]

/-- The Lévy–Khintchine integrand vanishes at jump size `0`. -/
@[simp]
theorem levyIntegrand_zero_right (t : ℝ) : levyIntegrand t 0 = 0 := by
  simp [levyIntegrand_def]

/-- Conjugating the Lévy–Khintchine integrand reverses the frequency. -/
@[simp]
theorem conj_levyIntegrand (t x : ℝ) :
    starRingEnd ℂ (levyIntegrand t x) = levyIntegrand (-t) x := by
  have hexp : starRingEnd ℂ (cexp (t * x * I)) = cexp ((-t : ℝ) * x * I) := by
    rw [← exp_conj]
    simp
  rw [levyIntegrand_def, levyIntegrand_def]
  simp [hexp]

/-- The Lévy–Khintchine integrand is jointly Borel measurable in the frequency and the jump
size. -/
@[fun_prop]
theorem measurable_uncurry_levyIntegrand : Measurable (Function.uncurry levyIntegrand) := by
  have h (p : ℝ × ℝ) : Function.uncurry levyIntegrand p =
      cexp (p.1 * p.2 * I) - 1 - (p.1 : ℂ) * (Real.truncate 1 p.2 : ℂ) * I :=
    levyIntegrand_def p.1 p.2
  rw [funext h]
  fun_prop

/-- The Lévy–Khintchine integrand is Borel measurable in the jump size. -/
@[fun_prop]
theorem measurable_levyIntegrand (t : ℝ) : Measurable (levyIntegrand t) :=
  measurable_uncurry_levyIntegrand.of_uncurry_left

/-- The Lévy–Khintchine integrand is continuous in the frequency. -/
@[fun_prop]
theorem continuous_levyIntegrand_left (x : ℝ) : Continuous fun t : ℝ ↦ levyIntegrand t x := by
  simp only [levyIntegrand_def]
  fun_prop

/-- The Lévy–Khintchine integrand is continuous in the jump size away from `|x| = 1`. -/
@[fun_prop]
theorem continuousAt_levyIntegrand_right (t : ℝ) {x : ℝ} (hx : |x| ≠ 1) :
    ContinuousAt (levyIntegrand t) x := by
  rw [funext (levyIntegrand_def t)]
  have := Real.continuousAt_truncate hx
  fun_prop

/-- **Quadratic bound for the Lévy–Khintchine integrand**:
`‖e^{itx} - 1 - i t x 1_{|x| ≤ 1}‖ ≤ (t² / 2 + 2) min 1 x²`. -/
theorem norm_levyIntegrand_le (t x : ℝ) :
    ‖levyIntegrand t x‖ ≤ (t ^ 2 / 2 + 2) * min 1 (x ^ 2) := by
  have ht : 0 ≤ t ^ 2 / 2 := by positivity
  by_cases hx : |x| ≤ 1
  · have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx
    have h := norm_exp_ofReal_mul_I_sub_one_sub_le (t * x)
    rw [ofReal_mul] at h
    rw [levyIntegrand_def, Real.truncate_of_abs_le hx, min_eq_right hx2]
    calc _ ≤ (t * x) ^ 2 / 2 := h
      _ ≤ (t ^ 2 / 2 + 2) * x ^ 2 := by nlinarith [sq_nonneg x]
  · have hx2 : 1 ≤ x ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ (le_of_lt (lt_of_not_ge hx))
    rw [levyIntegrand_def, Real.truncate_of_lt_abs (lt_of_not_ge hx), ofReal_zero, mul_zero,
      zero_mul, sub_zero, min_eq_left hx2, mul_one]
    calc _ ≤ ‖cexp (t * x * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I, norm_one]; norm_num
      _ ≤ t ^ 2 / 2 + 2 := by linarith

/-- A measure `ν` with `∫⁻ min 1 x² dν < ∞` integrates `min 1 x²`. -/
theorem integrable_min_one_sq {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun x ↦ le_min zero_le_one (sq_nonneg x))).1 hν.ne

/-- A measure that integrates `min 1 x` also integrates `min 1 x²`, since
`min 1 x² ≤ |min 1 x|`. -/
theorem lintegral_min_one_sq_lt_top_of_integrable_min_one {ν : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ min 1 x) ν) :
    ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞ := by
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt hint.abs.lintegral_lt_top
  rcases le_total 1 |x| with h | h
  · refine (min_le_left _ _).trans ?_
    rcases le_abs.1 h with hx | hx
    · simp [hx]
    · rwa [min_eq_right (by linarith)]
  · rw [min_eq_right ((le_abs_self x).trans h), ← sq_abs]
    exact (min_le_right _ _).trans (sq_le (abs_nonneg x) h)

/-- A measure `ν` with `∫⁻ min 1 x² dν < ∞` may be infinite near `0`, but
`r² ν {x | r < |x|} → 0` as `r → 0+`. -/
theorem tendsto_sq_mul_measureReal_abs_gt {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Tendsto (fun r ↦ r ^ 2 * ν.real {x | r < |x|}) (𝓝[>] 0) (𝓝 0) := by
  have hmeas (r : ℝ) : MeasurableSet {x : ℝ | r < |x|} := by measurability
  have hint : Tendsto (fun r ↦ ∫ x, {x | r < |x|}.indicator (fun _ ↦ r ^ 2) x ∂ν)
      (𝓝[>] 0) (𝓝 (∫ _, 0 ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ min 1 (x ^ 2))
      (Eventually.of_forall fun r ↦
        (measurable_const.indicator (hmeas r)).aestronglyMeasurable) ?_
      (integrable_min_one_sq hν) (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg r) x)]
      refine Set.indicator_apply_le' (fun hx ↦ ?_) fun _ ↦ by positivity
      exact le_min (pow_le_one₀ hr.1.le hr.2.le)
        (sq_le_sq.2 (by rw [abs_of_pos hr.1]; exact (Set.mem_ofPred.1 hx).le))
    · refine squeeze_zero (fun r ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg r) x)
        (fun r ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg r) x) ?_
      exact ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
  simpa [integral_indicator_const _ (hmeas _), mul_comm] using hint

/-- Every measure `ν` with `∫⁻ min 1 x² dν < ∞` integrates the difference of the two compensators
`x 1_{|x| ≤ 1}` and `sin x`. -/
theorem integrable_truncate_one_sub_sin {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Integrable (fun x ↦ Real.truncate 1 x - Real.sin x) ν :=
  (integrable_min_one_sq hν).mono' (by fun_prop) (ae_of_all _ Real.abs_truncate_one_sub_sin_le)

/-- The Lévy–Khintchine integrand is integrable against every measure `ν` with
`∫⁻ min 1 x² dν < ∞`. -/
theorem integrable_levyIntegrand {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t : ℝ) :
    Integrable (levyIntegrand t) ν :=
  ((integrable_min_one_sq hν).const_mul (t ^ 2 / 2 + 2)).mono'
    (measurable_levyIntegrand t).aestronglyMeasurable
    (ae_of_all _ (norm_levyIntegrand_le t))

/-- The second-order Taylor remainder `e^{itx} - 1 - itx` is integrable against every measure `μ`
integrating `x²`, being at most `t² x² / 2` in norm. Unlike `TauCeti.levyIntegrand`, it carries no
truncation, so `μ` is typically the restriction of a Lévy measure to `{|x| ≤ 1}`. -/
theorem integrable_cexp_ofReal_mul_I_sub_one_sub {μ : Measure ℝ}
    (hμ : Integrable (fun x : ℝ ↦ x ^ 2) μ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ cexp ((t * x : ℝ) * I) - 1 - (t * x : ℝ) * I) μ := by
  refine (hμ.const_mul (t ^ 2 / 2)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  calc ‖cexp ((t * x : ℝ) * I) - 1 - (t * x : ℝ) * I‖ ≤ (t * x) ^ 2 / 2 :=
        norm_exp_ofReal_mul_I_sub_one_sub_le (t * x)
    _ = t ^ 2 / 2 * x ^ 2 := by ring

/-- For every measure `ν` with `∫⁻ min 1 x² dν < ∞`, the integral of the Lévy–Khintchine
integrand against `ν` is continuous in the frequency. -/
theorem continuous_integral_levyIntegrand {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Continuous fun t : ℝ ↦ ∫ x, levyIntegrand t x ∂ν := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  refine continuousAt_of_dominated
    (bound := fun x ↦ ((|t₀| + 1) ^ 2 / 2 + 2) * min 1 (x ^ 2))
    (Eventually.of_forall fun t ↦ (measurable_levyIntegrand t).aestronglyMeasurable) ?_
    ((integrable_min_one_sq hν).const_mul _)
    (ae_of_all _ fun x ↦ (continuous_levyIntegrand_left x).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
  refine ae_of_all _ fun x ↦ (norm_levyIntegrand_le t x).trans ?_
  have ht' : |t| ≤ |t₀| + 1 := by
    have := abs_sub_abs_le_abs_sub t t₀
    rw [Metric.mem_ball, Real.dist_eq] at ht
    linarith
  have : t ^ 2 ≤ (|t₀| + 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht' 2
  gcongr

/-- A finite truncated second moment gives an integrable square on `[-1, 1]`. -/
theorem integrable_indicator_sq_of_lintegral_min_lt_top {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Integrable ((Set.Icc (-1) 1).indicator fun x : ℝ ↦ x ^ 2) ν :=
  (integrable_min_one_sq hν).mono' ((by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).indicator
    measurableSet_Icc).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Set.Icc (-1) 1
      · have : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx)
        simp [hx, this]
      · simp [hx, sq_nonneg])

/-- A finite truncated second moment suffices for integrability of `1 - cos (t x)`. -/
theorem integrable_one_sub_cos_mul_of_lintegral_min_lt_top {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t : ℝ) :
    Integrable (fun x ↦ 1 - Real.cos (t * x)) ν := by
  refine (integrable_levyIntegrand hν t).re.neg.congr (ae_of_all _ fun x ↦ ?_)
  simp

namespace LevyTriplet

/-- The Lévy measure of a triplet integrates `min 1 x²`. -/
theorem integrable_min_one_sq (T : LevyTriplet) :
    Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) T.levyMeasure :=
  TauCeti.integrable_min_one_sq T.lintegral_min_lt_top

/-- The small jumps of a Lévy measure have integrable square. -/
theorem integrable_indicator_sq (T : LevyTriplet) :
    Integrable ((Set.Icc (-1) 1).indicator fun x : ℝ ↦ x ^ 2) T.levyMeasure :=
  integrable_indicator_sq_of_lintegral_min_lt_top T.lintegral_min_lt_top

/-- The truncated second moment of the Lévy measure of any Lévy triplet vanishes as the
truncation shrinks. -/
theorem tendsto_integral_sq_levyMeasure_Icc_zero (T : LevyTriplet) :
    Tendsto (fun c : ℝ => ∫ r in Icc (-c) c, r ^ 2 ∂T.levyMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun c : ℝ =>
      ∫ r, (Icc (-c) c).indicator (fun r : ℝ => r ^ 2) r ∂T.levyMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := T.levyMeasure) (F := fun c r => (Icc (-c) c).indicator (fun r : ℝ => r ^ 2) r)
      (f := fun _ => (0 : ℝ)) (fun r => min 1 (r ^ 2)) ?_ ?_ T.integrable_min_one_sq ?_
    · simpa only [integral_zero] using hlim
    · refine Eventually.of_forall fun c => ?_
      exact ((measurable_id.pow_const 2).indicator measurableSet_Icc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds zero_lt_one)]
        with c hc hc1
      have hc0 : 0 < c := hc
      have hc1' : c < 1 := hc1
      filter_upwards with r
      rw [Real.norm_eq_abs]
      by_cases hr : r ∈ Icc (-c) c
      · have hmem : r ∈ Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hr.1, hc0, hc1'], by linarith [hr.2, hc1']⟩
        have hr2 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 (abs_le.2 hmem)
        rw [indicator_of_mem hr, abs_of_nonneg (sq_nonneg r), min_eq_right hr2]
      · rw [indicator_of_notMem hr, abs_zero]
        exact le_min zero_le_one (sq_nonneg r)
    · filter_upwards with r
      by_cases hr : r = 0
      · subst hr
        have hzero : (fun c : ℝ => (Icc (-c) c).indicator (fun r : ℝ => r ^ 2) 0) =
            fun _ => 0 := by
          funext c; simp
        rw [hzero]
        exact tendsto_const_nhds
      · have hne : 0 < |r| := abs_pos.mpr hr
        have hev : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), c < |r| :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hne)
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [hev] with c hc
        have hnot : r ∉ Icc (-c) c := by
          intro hmem
          have : |r| ≤ c := abs_le.mpr ⟨hmem.1, hmem.2⟩
          linarith
        rw [indicator_of_notMem hnot]
  refine h.congr' ?_
  filter_upwards with c
  exact integral_indicator measurableSet_Icc

/-- For a Lévy measure `ν`, `r² ν {x | r < |x|} → 0` as `r → 0+`. -/
theorem tendsto_sq_mul_measureReal_abs_gt (T : LevyTriplet) :
    Tendsto (fun r ↦ r ^ 2 * T.levyMeasure.real {x | r < |x|}) (𝓝[>] 0) (𝓝 0) :=
  TauCeti.tendsto_sq_mul_measureReal_abs_gt T.lintegral_min_lt_top

/-- If the tail of a Lévy measure satisfies `c x ^ (-α) ≤ ν {y | x < |y|}` for large `x`, with
`c > 0`, then `0 < α`. -/
theorem pos_of_le_measureReal_abs_gt (T : LevyTriplet) {α c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x in atTop, c * x ^ (-α) ≤ T.levyMeasure.real {y | x < |y|}) : 0 < α := by
  by_contra! hα
  refine hc.not_ge (ge_of_tendsto T.tendsto_measureReal_abs_gt_atTop ?_)
  filter_upwards [eventually_ge_atTop 1, h] with x hx hx'
  exact (le_mul_of_one_le_right hc.le (Real.one_le_rpow hx (by linarith))).trans hx'

/-- If the tail of a Lévy measure satisfies `c x ^ (-α) ≤ ν {y | x < |y|}` for small `x > 0`, with
`c > 0`, then `α < 2`. -/
theorem lt_two_of_le_measureReal_abs_gt (T : LevyTriplet) {α c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x in 𝓝[>] 0, c * x ^ (-α) ≤ T.levyMeasure.real {y | x < |y|}) : α < 2 := by
  by_contra! hα
  refine hc.not_ge (ge_of_tendsto T.tendsto_sq_mul_measureReal_abs_gt ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos, h] with x hx hx'
  have h1 : 1 ≤ x ^ (2 : ℝ) * x ^ (-α) := by
    rw [← Real.rpow_add hx.1]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith)
  rw [Real.rpow_two] at h1
  calc c ≤ c * (x ^ 2 * x ^ (-α)) := le_mul_of_one_le_right hc.le h1
    _ = x ^ 2 * (c * x ^ (-α)) := by ring
    _ ≤ x ^ 2 * T.levyMeasure.real {y | x < |y|} := by gcongr

/-- The Lévy–Khintchine integrand is integrable against the Lévy measure of every triplet. -/
theorem integrable_levyIntegrand (T : LevyTriplet) (t : ℝ) :
    Integrable (levyIntegrand t) T.levyMeasure :=
  TauCeti.integrable_levyIntegrand T.lintegral_min_lt_top t

/-- The Lévy–Khintchine exponent
`ψ(t) = i b t - σ² t² / 2 + ∫ (e^{itx} - 1 - i t x 1_{|x| ≤ 1}) dν(x)` of a triplet
`T = (b, σ², ν)`. -/
def exponent (T : LevyTriplet) (t : ℝ) : ℂ :=
  T.drift * t * I - (T.gaussVar : ℂ) * t ^ 2 / 2 + ∫ x, levyIntegrand t x ∂T.levyMeasure

/-- Unfolding `LevyTriplet.exponent`. -/
theorem exponent_def (T : LevyTriplet) (t : ℝ) :
    T.exponent t =
      T.drift * t * I - (T.gaussVar : ℂ) * t ^ 2 / 2 + ∫ x, levyIntegrand t x ∂T.levyMeasure :=
  (rfl)

/-- `x ↦ 1 - cos (t x)` is integrable against every Lévy measure: it is minus the real part of
the Lévy–Khintchine integrand. -/
theorem integrable_one_sub_cos_mul (T : LevyTriplet) (t : ℝ) :
    Integrable (fun x ↦ 1 - Real.cos (t * x)) T.levyMeasure :=
  integrable_one_sub_cos_mul_of_lintegral_min_lt_top T.lintegral_min_lt_top t

/-- The real part of the exponent: `-Re ψ(t) = σ² t² / 2 + ∫ (1 - cos (t x)) dν`. -/
theorem re_exponent (T : LevyTriplet) (t : ℝ) :
    (T.exponent t).re =
      -(T.gaussVar * t ^ 2 / 2 + ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure) := by
  apply neg_injective
  rw [neg_neg]
  have hre := integral_re (T.integrable_levyIntegrand t)
  simp only [RCLike.re_to_complex] at hre
  rw [exponent_def, add_re, ← hre, neg_add, ← integral_neg]
  simp [← ofReal_mul, ← ofReal_pow]

/-- The real part of the Lévy–Khintchine exponent is nonpositive. -/
theorem re_exponent_nonpos (T : LevyTriplet) (t : ℝ) : (T.exponent t).re ≤ 0 := by
  rw [T.re_exponent, neg_nonpos]
  exact add_nonneg (by positivity) (T.levyMeasure.integral_one_sub_cos_mul_nonneg t)

/-- **The sign of the exponent.** Let `ψ` be the exponent of a triplet, `t > 0` and `Re ψ(u) < 0`.
Then `exp (-t ψ(u))` is not the value at `u` of the characteristic function of a probability
measure, since its modulus is greater than `1`. -/
theorem _root_.MeasureTheory.Measure.charFun_ne_cexp_neg_mul_exponent (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (T : LevyTriplet) {t : ℝ≥0} (ht : 0 < t) {u : ℝ}
    (hu : (T.exponent u).re < 0) : charFun μ u ≠ cexp (-(t * T.exponent u)) := fun h ↦ by
  have h1 := norm_charFun_le_one (μ := μ) u
  rw [h, norm_exp, Real.exp_le_one_iff, neg_re, re_ofReal_mul] at h1
  linarith [mul_neg_of_pos_of_neg (NNReal.coe_pos.2 ht) hu]

/-- A measure `ρ` below the Lévy measure of `T` bounds the real part of the exponent by the
compound Poisson exponent of `ρ`: `Re ψ(t) ≤ Re (charFun ρ t) - ρ(ℝ)`. -/
theorem re_exponent_le_of_le (T : LevyTriplet) {ρ : Measure ℝ} (hρ : ρ ≤ T.levyMeasure) (t : ℝ) :
    (T.exponent t).re ≤ (charFun ρ t).re - ρ.real Set.univ := by
  -- For an infinite `ρ` the right side is `0 - 0`.
  by_cases hρf : IsFiniteMeasure ρ
  swap
  · simpa [charFun_of_not_isFiniteMeasure hρf, measureReal_def, not_isFiniteMeasure_iff.1 hρf]
      using T.re_exponent_nonpos t
  have h1 := measureReal_univ_sub_re_charFun (μ := ρ) t
  have h2 : ∫ x, (1 - Real.cos (t * x)) ∂ρ ≤ ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure :=
    integral_mono_measure hρ (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.cos_le_one _))
      (T.integrable_one_sub_cos_mul t)
  have h3 : 0 ≤ (T.gaussVar : ℝ) * t ^ 2 / 2 := by positivity
  rw [T.re_exponent]
  linarith

/-- The Lévy–Khintchine exponent vanishes at frequency `0`. -/
@[simp]
theorem exponent_zero (T : LevyTriplet) : T.exponent 0 = 0 := by
  simp [exponent_def]

/-- The Lévy–Khintchine exponent at `-t` is the conjugate of the exponent at `t`. -/
@[simp]
theorem exponent_neg (T : LevyTriplet) (t : ℝ) :
    T.exponent (-t) = starRingEnd ℂ (T.exponent t) := by
  simp only [exponent_def, map_add, map_sub, map_mul, map_div₀, map_pow, conj_ofReal, conj_I,
    map_ofNat, ← integral_conj, conj_levyIntegrand, ofReal_neg]
  ring

/-- The Lévy–Khintchine exponent is continuous. -/
@[fun_prop]
theorem continuous_exponent (T : LevyTriplet) : Continuous T.exponent :=
  (by fun_prop : Continuous fun t : ℝ ↦ T.drift * t * I - (T.gaussVar : ℂ) * t ^ 2 / 2).add
    (continuous_integral_levyIntegrand T.lintegral_min_lt_top)

/-- **Quadratic growth of the exponent**: with `M = ∫ min 1 x² dν`,
`‖ψ(t)‖ ≤ (|b| + σ² / 2 + 2 M) (1 + t²)`. -/
theorem norm_exponent_le (T : LevyTriplet) (t : ℝ) :
    ‖T.exponent t‖ ≤
      (|T.drift| + T.gaussVar / 2 + 2 * ∫ x, min 1 (x ^ 2) ∂T.levyMeasure) * (1 + t ^ 2) := by
  have hM : 0 ≤ ∫ x, min 1 (x ^ 2) ∂T.levyMeasure :=
    integral_nonneg fun x ↦ le_min zero_le_one (sq_nonneg x)
  have hjump : ‖∫ x, levyIntegrand t x ∂T.levyMeasure‖ ≤
      (t ^ 2 / 2 + 2) * ∫ x, min 1 (x ^ 2) ∂T.levyMeasure := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (T.integrable_min_one_sq.const_mul _)
      (ae_of_all _ (norm_levyIntegrand_le t))
  have hdrift : ‖(T.drift * t * I : ℂ)‖ = |T.drift| * |t| := by simp
  have hgauss : ‖(T.gaussVar * t ^ 2 / 2 : ℂ)‖ = T.gaussVar * t ^ 2 / 2 := by simp
  have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  rw [exponent_def]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans_eq
    (congrArg₂ (· + ·) hdrift hgauss)) hjump).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left ht (abs_nonneg T.drift), T.gaussVar.coe_nonneg,
    mul_nonneg hM (sq_nonneg t)]

/-- **The exponent of a scaled triplet.** The Lévy–Khintchine exponent of `c • T` is `c` times
the exponent of `T`, by linearity of the integral. -/
@[simp]
theorem exponent_smul (c : ℝ≥0) (T : LevyTriplet) (u : ℝ) :
    (c • T).exponent u = c * T.exponent u := by
  simp only [exponent_def, smul_drift, smul_gaussVar, smul_levyMeasure,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  push_cast
  ring

/-- The Lévy–Khintchine exponent of the zero triplet is `0`. -/
@[simp]
theorem zero_exponent (u : ℝ) : (0 : LevyTriplet).exponent u = 0 := by
  simp [exponent_def]

/-- **The exponent of a sum of triplets.** The Lévy–Khintchine exponent of `T + S` is the sum of the
exponents of `T` and `S`. -/
@[simp]
theorem exponent_add (T S : LevyTriplet) (u : ℝ) :
    (T + S).exponent u = T.exponent u + S.exponent u := by
  simp only [exponent_def, add_drift, add_gaussVar, add_levyMeasure,
    integral_add_measure (T.integrable_levyIntegrand u) (S.integrable_levyIntegrand u)]
  push_cast
  ring

/-- The exponent of the pure-jump part of `T` is the integral of the Lévy–Khintchine integrand
against the Lévy measure of `T`. -/
@[simp]
theorem exponent_jumpPart (T : LevyTriplet) (u : ℝ) :
    T.jumpPart.exponent u = ∫ x, levyIntegrand u x ∂T.levyMeasure := by
  simp [exponent_def]

/-- **Integrable truncation.** When the Lévy measure `ν` of `T = (b, σ², ν)` integrates
`x 1_{|x| ≤ 1}`, the truncation term integrates separately and
`ψ(t) = i (b - ∫ x 1_{|x| ≤ 1} dν) t - σ² t² / 2 + ∫ (e^{itx} - 1) dν(x)`. -/
theorem exponent_eq_of_integrable_truncate (T : LevyTriplet)
    (h : Integrable (Real.truncate 1) T.levyMeasure) (t : ℝ) :
    T.exponent t = ((T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure : ℝ) : ℂ) * t * I -
      (T.gaussVar : ℂ) * t ^ 2 / 2 + ∫ x, (cexp (t * x * I) - 1) ∂T.levyMeasure := by
  have hsplit : (fun x : ℝ ↦ cexp (t * x * I) - 1) =
      fun x ↦ levyIntegrand t x + t * I * (Real.truncate 1 x : ℂ) := by
    funext x
    rw [levyIntegrand_def]
    ring
  have h' : Integrable (fun x ↦ (Real.truncate 1 x : ℂ)) T.levyMeasure := h.ofReal
  rw [hsplit, integral_add (T.integrable_levyIntegrand t) (h'.const_mul _),
    integral_const_mul, integral_complex_ofReal, exponent_def]
  push_cast
  ring

/-- A finite Lévy measure integrates the truncation `x 1_{|x| ≤ 1}`. -/
theorem integrable_truncate_levyMeasure (T : LevyTriplet) [IsFiniteMeasure T.levyMeasure] :
    Integrable (Real.truncate 1) T.levyMeasure :=
  memLp_one_iff_integrable.1 (aemeasurable_id.memLp_truncate_comp 1 1)

/-- **Finite Lévy measures.** When the Lévy measure `ν` of `T = (b, σ², ν)` is finite, the
truncation term integrates separately and
`ψ(t) = i (b - ∫ x 1_{|x| ≤ 1} dν) t - σ² t² / 2 + ∫ (e^{itx} - 1) dν(x)`. -/
theorem exponent_eq_of_isFiniteMeasure (T : LevyTriplet) [IsFiniteMeasure T.levyMeasure]
    (t : ℝ) :
    T.exponent t = ((T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure : ℝ) : ℂ) * t * I -
      (T.gaussVar : ℂ) * t ^ 2 / 2 + ∫ x, (cexp (t * x * I) - 1) ∂T.levyMeasure :=
  T.exponent_eq_of_integrable_truncate T.integrable_truncate_levyMeasure t

/-- **Splitting the exponent at jumps of size `1`.** The exponent of a triplet is that of the
triplet with its Lévy measure restricted to the jumps larger than `1`, plus the fully compensated
integral over the jumps of size at most `1`. -/
theorem exponent_restrict_one_lt_abs_add (T : LevyTriplet) (t : ℝ) :
    (T.restrict {x : ℝ | 1 < |x|}).exponent t +
      ∫ x in {x : ℝ | |x| ≤ 1}, (cexp ((t * x : ℝ) * I) - 1 - (t * x : ℝ) * I) ∂T.levyMeasure =
        T.exponent t := by
  have hm : MeasurableSet {x : ℝ | |x| ≤ 1} := measurableSet_le measurable_norm measurable_const
  have hc : {x : ℝ | |x| ≤ 1}ᶜ = {x : ℝ | 1 < |x|} := by ext; simp
  have hs : ∫ x in {x : ℝ | |x| ≤ 1}, (cexp ((t * x : ℝ) * I) - 1 - (t * x : ℝ) * I)
      ∂T.levyMeasure = ∫ x in {x : ℝ | |x| ≤ 1}, levyIntegrand t x ∂T.levyMeasure :=
    setIntegral_congr_fun hm fun x hx ↦ by
      simp [levyIntegrand_def, Real.truncate_of_abs_le hx]
  rw [hs, exponent_def, exponent_def, restrict_drift, restrict_gaussVar, restrict_levyMeasure, ← hc,
    ← integral_add_compl hm (T.integrable_levyIntegrand t)]
  ring

/-- The normalized symmetric second difference cancels the drift and the truncation term.
For fixed `h`, the remaining jump integrand is `O(x²)` at the origin. -/
theorem exponent_sub_add_div_two (T : LevyTriplet) (t h : ℝ) :
    T.exponent t - (T.exponent (t + h) + T.exponent (t - h)) / 2 =
      (T.gaussVar : ℂ) / 2 * ↑(h ^ 2) +
        ∫ x, ↑(1 - Real.cos (h * x)) * cexp (t * x * I) ∂T.levyMeasure := by
  have hdiff (x : ℝ) : ↑(1 - Real.cos (h * x)) * cexp (t * x * I) =
      levyIntegrand t x - (levyIntegrand (t + h) x + levyIntegrand (t - h) x) / 2 := by
    simp only [levyIntegrand_def, ofReal_sub, ofReal_one, ofReal_cos, ofReal_mul, ofReal_add,
      Complex.cos]
    simp only [sub_eq_add_neg, add_mul, neg_mul, Complex.exp_add]
    ring
  simp_rw [hdiff]
  have hp := T.integrable_levyIntegrand (t + h)
  have hm := T.integrable_levyIntegrand (t - h)
  have havg := (hp.add hm).div_const 2
  simp only [Pi.add_apply] at havg
  rw [integral_sub (T.integrable_levyIntegrand t) havg, integral_div, integral_add hp hm]
  simp only [exponent_def, ofReal_pow, ofReal_add, ofReal_sub]
  ring

/-- The Gaussian part of the exponent is dominated by its real part: `σ² u² / 2 ≤ -Re ψ(u)`, the
difference being `∫ (1 - cos (u x)) dν(x)`. -/
theorem gaussVar_mul_sq_div_two_le_neg_re_exponent (T : LevyTriplet) (u : ℝ) :
    T.gaussVar * u ^ 2 / 2 ≤ -(T.exponent u).re := by
  -- The symmetric second difference of the exponent at `0` is `-Re ψ(u)`.
  have h := congrArg Complex.re (T.exponent_sub_add_div_two 0 u)
  simp only [exponent_zero, zero_add, zero_sub, exponent_neg, add_conj, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, integral_complex_ofReal] at h
  norm_cast at h
  push_cast at h
  have h0 : 0 ≤ ∫ x, (1 - Real.cos (u * x)) ∂T.levyMeasure :=
    integral_nonneg fun x ↦ sub_nonneg.2 (Real.cos_le_one _)
  linarith

end LevyTriplet

/-- A measure `μ` on `ℝ` has Lévy–Khintchine triplet `T` when its characteristic function is
`exp ∘ ψ` for the Lévy–Khintchine exponent `ψ` of `T`. -/
def HasLevyTriplet (μ : Measure ℝ) (T : LevyTriplet) : Prop :=
  ∀ t, charFun μ t = cexp (T.exponent t)

/-- Unfolding `HasLevyTriplet`. -/
theorem hasLevyTriplet_iff {μ : Measure ℝ} {T : LevyTriplet} :
    HasLevyTriplet μ T ↔ ∀ t, charFun μ t = cexp (T.exponent t) :=
  (Iff.rfl)

/-- A measure with a Lévy–Khintchine triplet has characteristic function `exp ∘ ψ`. -/
theorem HasLevyTriplet.charFun_eq {μ : Measure ℝ} {T : LevyTriplet} (h : HasLevyTriplet μ T)
    (t : ℝ) : charFun μ t = cexp (T.exponent t) :=
  h t

/-- The modulus of the characteristic function is the exponential of the real part of the
Lévy–Khintchine exponent. -/
theorem HasLevyTriplet.norm_charFun {μ : Measure ℝ} {T : LevyTriplet} (h : HasLevyTriplet μ T)
    (t : ℝ) : ‖charFun μ t‖ = Real.exp (T.exponent t).re := by
  rw [h.charFun_eq, Complex.norm_exp]

/-- A measure with a Lévy–Khintchine triplet is a probability measure, since its total mass is
`charFun μ 0 = exp (ψ(0)) = 1`. -/
theorem HasLevyTriplet.isProbabilityMeasure {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) : IsProbabilityMeasure μ := by
  have h0 : μ Set.univ = 1 := by
    simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using h.charFun_eq 0
  exact ⟨h0⟩

/-- **Uniqueness.** A Lévy–Khintchine triplet determines its law: two measures with the same
triplet have the same characteristic function `exp ∘ ψ`, hence are equal. -/
theorem HasLevyTriplet.measure_eq {μ ν : Measure ℝ} {T : LevyTriplet} (hμ : HasLevyTriplet μ T)
    (hν : HasLevyTriplet ν T) : μ = ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  exact Measure.ext_of_charFun <| funext fun t ↦ by rw [hμ.charFun_eq, hν.charFun_eq]

/-- **Convolutions.** If `μ` has triplet `T` and `ν` has triplet `S`, then `μ ∗ ν` has triplet
`T + S`. -/
theorem HasLevyTriplet.conv {μ ν : Measure ℝ} {T S : LevyTriplet} (hμ : HasLevyTriplet μ T)
    (hν : HasLevyTriplet ν S) : HasLevyTriplet (μ ∗ ν) (T + S) := fun t ↦ by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  rw [charFun_conv, hμ.charFun_eq, hν.charFun_eq, LevyTriplet.exponent_add, Complex.exp_add]

/-- **Independent sums.** If `X` and `Y` are independent and their laws have the triplets `T` and
`S`, then the law of `X + Y` has the triplet `T + S`. -/
theorem HasLevyTriplet.map_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}
    {T S : LevyTriplet} (hX : HasLevyTriplet (P.map X) T) (hY : HasLevyTriplet (P.map Y) S)
    (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P) (hXY : ProbabilityTheory.IndepFun X Y P) :
    HasLevyTriplet (P.map (X + Y)) (T + S) := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  rw [hXY.map_add_eq_map_conv_map₀' hXm hYm inferInstance inferInstance]
  exact hX.conv hY

end TauCeti
