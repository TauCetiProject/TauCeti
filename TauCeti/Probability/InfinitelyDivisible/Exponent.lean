/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.InfinitelyDivisible.LevyTriplet
public import TauCeti.Data.Real.Truncation
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor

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
* `TauCeti.LevyTriplet.exponent_zero`, `TauCeti.LevyTriplet.exponent_neg`,
  `TauCeti.LevyTriplet.continuous_exponent`: `ψ(0) = 0`, `ψ(-t) = conj ψ(t)`, and `ψ` is
  continuous.
* `TauCeti.LevyTriplet.exponent_smul`: the exponent of `c • T` is `c` times the exponent of `T`.
* `TauCeti.LevyTriplet.re_exponent`, `TauCeti.HasLevyTriplet.norm_charFun`,
  `TauCeti.HasLevyTriplet.norm_charFun_sq`: the real part of the exponent is
  `-(σ² t² / 2 + ∫ (1 - cos (t x)) dν(x))`, which gives the modulus of the characteristic function
  and its square.
* `TauCeti.LevyTriplet.exponent_eq_of_isFiniteMeasure`: for a finite Lévy measure, the exponent
  with the truncation term integrated separately.
* `TauCeti.HasLevyTriplet.isProbabilityMeasure`: a measure with a triplet is a probability
  measure.
* `TauCeti.HasLevyTriplet.measure_eq`: a triplet determines its law.

The integrand bound, the integrability and the properties of the exponent are adapted from the
`lean-CKMA` project (https://github.com/bjbraams/lean-CKMA), file
`CKMA/Probability/InfinitelyDivisible/Exponent.lean`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Corollary 7.6,
  p. 151: the source of the truncation `1_{|x| ≤ 1}` used here.
* A. Klenke, *Probability Theory*, 2nd ed., Springer, 2014, Definition 16.16 and Theorem 16.17.
  Klenke truncates with `1_{|x| < 1}`; the two drifts differ by `∫_{|x| = 1} x dν`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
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

/-- The real part of the Lévy–Khintchine integrand is `cos (t x) - 1`. -/
@[simp]
theorem re_levyIntegrand (t x : ℝ) : (levyIntegrand t x).re = Real.cos (t * x) - 1 := by
  simp [levyIntegrand_def, ← ofReal_mul, exp_ofReal_mul_I_re]

/-- The Lévy–Khintchine integrand is Borel measurable in the jump size. -/
@[fun_prop]
theorem measurable_levyIntegrand (t : ℝ) : Measurable (levyIntegrand t) := by
  rw [funext (levyIntegrand_def t)]
  fun_prop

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
    have h := norm_exp_ofReal_mul_I_sub_sum_le 2 (t * x)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add, ofReal_mul,
      Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h
    rw [levyIntegrand_def, Real.truncate_of_abs_le hx, min_eq_right hx2, sub_sub]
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

/-- The Lévy–Khintchine integrand is integrable against every measure `ν` with
`∫⁻ min 1 x² dν < ∞`. -/
theorem integrable_levyIntegrand {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t : ℝ) :
    Integrable (levyIntegrand t) ν :=
  ((integrable_min_one_sq hν).const_mul (t ^ 2 / 2 + 2)).mono'
    (measurable_levyIntegrand t).aestronglyMeasurable
    (ae_of_all _ (norm_levyIntegrand_le t))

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

namespace LevyTriplet

/-- The Lévy measure of a triplet integrates `min 1 x²`. -/
theorem integrable_min_one_sq (T : LevyTriplet) :
    Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) T.levyMeasure :=
  TauCeti.integrable_min_one_sq T.lintegral_min_lt_top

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

/-- **The exponent of a scaled triplet.** The Lévy–Khintchine exponent of `c • T` is `c` times
the exponent of `T`, by linearity of the integral. -/
@[simp]
theorem exponent_smul (c : ℝ≥0) (T : LevyTriplet) (u : ℝ) :
    (c • T).exponent u = c * T.exponent u := by
  simp only [exponent_def, smul_drift, smul_gaussVar, smul_levyMeasure,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  push_cast
  ring

/-- **Finite Lévy measures.** When the Lévy measure `ν` of `T = (b, σ², ν)` is finite, the
truncation term integrates separately and
`ψ(t) = i (b - ∫ x 1_{|x| ≤ 1} dν) t - σ² t² / 2 + ∫ (e^{itx} - 1) dν(x)`. -/
theorem exponent_eq_of_isFiniteMeasure (T : LevyTriplet) [IsFiniteMeasure T.levyMeasure]
    (t : ℝ) :
    T.exponent t = ((T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure : ℝ) : ℂ) * t * I -
      (T.gaussVar : ℂ) * t ^ 2 / 2 + ∫ x, (cexp (t * x * I) - 1) ∂T.levyMeasure := by
  have htrunc : Integrable (fun x ↦ (Real.truncate 1 x : ℂ)) T.levyMeasure :=
    (Integrable.of_bound (Real.measurable_truncate 1).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simp [Real.abs_truncate_le zero_le_one x])).ofReal
  have hsplit : (fun x : ℝ ↦ cexp (t * x * I) - 1) =
      fun x ↦ levyIntegrand t x + t * I * (Real.truncate 1 x : ℂ) := by
    funext x
    rw [levyIntegrand_def]
    ring
  rw [hsplit, integral_add (T.integrable_levyIntegrand t) (htrunc.const_mul _),
    integral_const_mul, integral_complex_ofReal, exponent_def]
  push_cast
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

/-- The function `x ↦ 1 - cos (t x)` is integrable against the Lévy measure of every triplet: it is
the real part of `-levyIntegrand t`. -/
theorem integrable_one_sub_cos_mul (T : LevyTriplet) (t : ℝ) :
    Integrable (fun x ↦ 1 - Real.cos (t * x)) T.levyMeasure :=
  (T.integrable_levyIntegrand t).re.neg.congr (ae_of_all _ fun x ↦ by simp)

/-- **The real part of the exponent** is `-(σ² t² / 2 + ∫ (1 - cos (t x)) dν(x))`; the drift and the
truncation do not enter. -/
theorem re_exponent (T : LevyTriplet) (t : ℝ) :
    (T.exponent t).re =
      -(T.gaussVar * t ^ 2 / 2 + ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure) := by
  have hint : (∫ x, levyIntegrand t x ∂T.levyMeasure).re =
      -∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure := by
    rw [← integral_neg, ← RCLike.re_eq_complex_re, ← integral_re (T.integrable_levyIntegrand t)]
    simp
  have hgauss : (T.drift * t * I - (T.gaussVar : ℂ) * t ^ 2 / 2).re =
      -(T.gaussVar * t ^ 2 / 2) := by
    simp [← ofReal_pow]
  rw [exponent_def, add_re, hint, hgauss, neg_add]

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

/-- A measure with a Lévy–Khintchine triplet is a probability measure, since its total mass is
`charFun μ 0 = exp (ψ(0)) = 1`. -/
theorem HasLevyTriplet.isProbabilityMeasure {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) : IsProbabilityMeasure μ := by
  have h0 : μ Set.univ = 1 := by
    simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using h.charFun_eq 0
  exact ⟨h0⟩

/-- The modulus of the characteristic function of a law with triplet `(b, σ², ν)` is
`exp (-(σ² t² / 2 + ∫ (1 - cos (t x)) dν(x)))`. -/
theorem HasLevyTriplet.norm_charFun {μ : Measure ℝ} {T : LevyTriplet} (h : HasLevyTriplet μ T)
    (t : ℝ) : ‖charFun μ t‖ =
      Real.exp (-(T.gaussVar * t ^ 2 / 2 + ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure)) := by
  rw [h.charFun_eq, norm_exp, T.re_exponent]

/-- The squared modulus of the characteristic function of a law with triplet `(b, σ², ν)` is
`exp (-(σ² t² + 2 ∫ (1 - cos (t x)) dν(x)))`. -/
theorem HasLevyTriplet.norm_charFun_sq {μ : Measure ℝ} {T : LevyTriplet} (h : HasLevyTriplet μ T)
    (t : ℝ) : ‖charFun μ t‖ ^ 2 =
      Real.exp (-(T.gaussVar * t ^ 2 + 2 * ∫ x, (1 - Real.cos (t * x)) ∂T.levyMeasure)) := by
  rw [h.norm_charFun, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- **Uniqueness.** A Lévy–Khintchine triplet determines its law: two measures with the same
triplet have the same characteristic function `exp ∘ ψ`, hence are equal. -/
theorem HasLevyTriplet.measure_eq {μ ν : Measure ℝ} {T : LevyTriplet} (hμ : HasLevyTriplet μ T)
    (hν : HasLevyTriplet ν T) : μ = ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  exact Measure.ext_of_charFun <| funext fun t ↦ by rw [hμ.charFun_eq, hν.charFun_eq]

end TauCeti
