/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Analysis.Complex.ContinuousLog.DistLog
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Uniqueness of the Lévy–Khintchine triplet

For a triplet `T = (b, σ², ν)`, averaging minus one half of the symmetric second difference
of its exponent gives the characteristic function of the finite measure
`T.sincMeasure = (σ² / 6) δ₀ + (1 - sinc x) ν(dx)`. The mass at zero recovers the Gaussian
variance, and the reciprocal weight recovers the Lévy measure. This also expresses the
characteristic function of a finite measure in terms of the exponent on a compact interval,
as needed to study convergence of triplets. The link to the law is the distinguished
logarithm identity used in `TauCeti.IsLevyProcessInLaw.charFun_map`, here stated for any
measure with a triplet.

* `TauCeti.LevyTriplet.charFun_sincMeasure` gives the averaged difference formula.
* `TauCeti.LevyTriplet.exponent_injective` recovers the entire triplet from the exponent.
* `TauCeti.HasLevyTriplet.unique` states that a law has at most one triplet.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Lemma II.2, p. 29.
* A. Klenke, *Probability Theory*, 3rd ed., Theorem 16.17, p. 376.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ENNReal NNReal

namespace TauCeti

namespace LevyTriplet

variable (T : LevyTriplet)

/-- The finite measure encoding the Gaussian variance and the jumps in the averaged
second differences of the exponent. -/
def sincMeasure : Measure ℝ :=
  (T.gaussVar / 6 : ℝ≥0) • Measure.dirac 0 +
    T.levyMeasure.withDensity (fun x ↦ ENNReal.ofReal (1 - Real.sinc x))

/-- Decomposition of the weighted measure into its Gaussian and jump parts. -/
theorem sincMeasure_def :
    T.sincMeasure = (T.gaussVar / 6 : ℝ≥0) • Measure.dirac 0 +
      T.levyMeasure.withDensity (fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) :=
  (rfl)

private theorem isFiniteMeasure_sinc_part :
    IsFiniteMeasure (T.levyMeasure.withDensity (fun x ↦ ENNReal.ofReal (1 - Real.sinc x))) := by
  apply isFiniteMeasure_withDensity
  refine (lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop) (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.sinc_le_one x))).2 ?_
  refine (T.integrable_min_one_sq.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.sinc_le_one x)),
    mul_min_of_nonneg _ _ zero_le_two]
  exact le_min (by linarith [Real.neg_one_le_sinc x])
    (by linarith [(abs_le.mp (Real.abs_sinc_sub_one_le x)).1, sq_nonneg x])

instance : IsFiniteMeasure T.sincMeasure := by
  rw [sincMeasure_def]
  have := T.isFiniteMeasure_sinc_part
  infer_instance

/-- The atom at zero records exactly one sixth of the Gaussian variance. -/
@[simp]
theorem sincMeasure_singleton_zero :
    T.sincMeasure {0} = ↑(T.gaussVar / 6 : ℝ≥0) := by
  simp [sincMeasure_def, withDensity_apply, T.measure_zero, Measure.restrict_eq_zero.mpr]

/-- Weighting by the real reciprocal of `1 - sinc x` discards the Gaussian atom
(the reciprocal is zero at zero) and recovers the entire Lévy measure. -/
@[simp]
theorem withDensity_inv_sincMeasure :
    T.sincMeasure.withDensity (fun x ↦ ENNReal.ofReal (1 - Real.sinc x)⁻¹) = T.levyMeasure := by
  rw [sincMeasure_def, withDensity_add_measure, ENNReal.smul_def, withDensity_smul_measure,
    dirac_withDensity]
  simp only [Real.sinc_zero, sub_self, inv_zero, ENNReal.ofReal_zero, zero_smul, smul_zero,
    zero_add]
  have hpos : ∀ᵐ x ∂T.levyMeasure, 0 < 1 - Real.sinc x := by
    filter_upwards [compl_mem_ae_iff.mpr T.measure_zero] with x hx
    have hx' : x ≠ 0 := by simpa using hx
    refine sub_pos.mpr ((le_abs_self _).trans_lt ?_)
    rw [Real.sinc_of_ne_zero hx', abs_div, div_lt_one (abs_pos.mpr hx')]
    exact Real.abs_sin_lt_abs hx'
  refine Eq.trans (withDensity_congr_ae ?_) (withDensity_inv_same (by fun_prop)
    (hpos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top))
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hpos] with x hx
  exact ENNReal.ofReal_inv_of_pos hx

/-- The normalized symmetric second difference cancels the drift and the truncation term.
For fixed `h`, the remaining jump integrand is `O(x²)` at the origin. -/
theorem exponent_sub_add_div_two (t h : ℝ) :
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

private theorem integrable_secondDifference (t : ℝ) :
    Integrable (Function.uncurry fun h x : ℝ ↦ ↑(1 - Real.cos (h * x)) * cexp (t * x * I))
      ((volume.restrict (Set.uIoc 0 1)).prod T.levyMeasure) := by
  have h : IntervalIntegrable (fun h : ℝ ↦ h ^ 2 / 2 + 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine ((intervalIntegrable_iff.mp h).mul_prod T.integrable_min_one_sq).mono'
    (by fun_prop) (ae_of_all _ fun ⟨h, x⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I,
    mul_one, norm_real, Real.norm_eq_abs]
  have hRe : (levyIntegrand h x).re = Real.cos (h * x) - 1 := by
    simp [levyIntegrand_def, ← ofReal_mul, exp_ofReal_mul_I_re]
  rw [abs_sub_comm, ← hRe]
  exact (abs_re_le_norm _).trans (norm_levyIntegrand_le h x)

/-- The characteristic function of `sincMeasure` is the average over `0 ≤ h ≤ 1` of
`ψ(t) - (ψ(t+h) + ψ(t-h)) / 2`, where `ψ` is the Lévy–Khintchine exponent. -/
theorem charFun_sincMeasure (t : ℝ) :
    charFun T.sincMeasure t =
      ∫ h in (0 : ℝ)..1, T.exponent t - (T.exponent (t + h) + T.exponent (t - h)) / 2 := by
  have : SigmaFinite T.levyMeasure := by
    rw [← T.withDensity_inv_sincMeasure]
    infer_instance
  -- The quadratic bound permits Fubini even when the jump measure has infinite mass.
  have hint := T.integrable_secondDifference t
  have hpart := T.isFiniteMeasure_sinc_part
  have havg := hint.integral_prod_left
  simp only [Function.uncurry_apply_pair] at havg
  simp_rw [T.exponent_sub_add_div_two]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_iff.mpr havg),
    intervalIntegral_integral_swap hint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_pow]
  rw [sincMeasure_def, charFun_add_measure, charFun_smul_nnreal_measure, charFun_dirac,
    charFun_apply_real, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  · norm_num
    ring
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hcos : IntervalIntegrable (fun h ↦ Real.cos (h * x)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hderiv (h : ℝ) : HasDerivAt (fun s ↦ s * Real.sinc (x * s)) (Real.cos (h * x)) h :=
      (Real.hasDerivAt_mul_sinc_mul x h).congr_deriv (by rw [mul_comm])
    dsimp only
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_sub intervalIntegrable_const hcos,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hderiv h) hcos,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.sinc_le_one x)), Complex.real_smul]
    simp

/-- The Lévy–Khintchine exponent determines the triplet, including its drift for the
fixed truncation. -/
theorem exponent_injective : Function.Injective exponent := by
  intro T S h
  have hm : T.sincMeasure = S.sincMeasure := by
    apply Measure.ext_of_charFun
    funext t
    rw [T.charFun_sincMeasure, S.charFun_sincMeasure, h]
  have hv : T.gaussVar = S.gaussVar := by
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) hm
    simp only [sincMeasure_singleton_zero, ENNReal.coe_inj] at h0
    exact (div_left_inj₀ (by norm_num : (6 : ℝ≥0) ≠ 0)).mp h0
  have hν : T.levyMeasure = S.levyMeasure := by
    rw [← T.withDensity_inv_sincMeasure, ← S.withDensity_inv_sincMeasure, hm]
  refine LevyTriplet.ext ?_ hv hν
  -- With the variance and jumps fixed, frequency one determines the drift.
  have h1 := congrFun h 1
  simpa [exponent_def, hv, hν, I_ne_zero] using h1

end LevyTriplet

/-- The exponent of any triplet of a law is the distinguished logarithm of its
characteristic function. -/
theorem HasLevyTriplet.distLog_charFun {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) : distLog (charFun μ) = T.exponent := by
  rw [funext h.charFun_eq, distLog_cexp T.continuous_exponent T.exponent_zero]

/-- **Uniqueness of the Lévy–Khintchine triplet.** A law on the real line determines
its drift, Gaussian variance and Lévy measure for the fixed truncation. -/
theorem HasLevyTriplet.unique {μ : Measure ℝ} {T S : LevyTriplet}
    (h : HasLevyTriplet μ T) (h' : HasLevyTriplet μ S) : T = S :=
  LevyTriplet.exponent_injective (h.distLog_charFun.symm.trans h'.distLog_charFun)

end TauCeti
