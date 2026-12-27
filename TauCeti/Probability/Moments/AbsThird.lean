/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Third moments

This file expands the third moment of a real random variable about its mean, and compares the
second and first absolute moments with the third.

Let `X` be a real random variable with a finite third moment on a probability space, with mean
`m = E X`. Expanding `X³ = ((X - m) + m)³` and integrating gives

    E[X³] = E[(X - m)³] + 3 m Var[X] + m³,

since `E[X - m] = 0`. The third moment about the mean is the term that a cubic entropy bound
leaves to be estimated.

For the same `X`,

    E[X²] · E|X| ≤ E|X|³.

It is a consequence of Lyapunov's inequality `‖X‖_p ≤ ‖X‖_q` for `p ≤ q`, but has a direct
proof: with `m = E|X|`,

    E|X|³ - E[X²] · m = E[(|X| - m)² (|X| + m)] ≥ 0,

since `E[m² (|X| - m)] = 0`. In Stein's method it turns a bound of the form
`2 E[X²] E|X| + E|X|³` on a single summand into `3 E|X|³`.

Centring costs at most a constant factor: `E|X - E[X]|³ ≤ 8 E|X|³`, which is the case of exponent
`3` of the bound on the mean oscillation in `TauCeti.MeasureTheory.Integral.Average.Oscillation`. So
a bound on third absolute moments, uniform over a family of laws, gives one on third absolute
central moments.

## Main results

* `MeasureTheory.MemLp.integral_pow_three_eq_integral_sub_pow_three_add`:
  `E[X³] = E[(X - E X)³] + 3 (E X) Var[X] + (E X)³`.
* `MeasureTheory.MemLp.integral_sq_mul_integral_abs_le_integral_abs_pow_three`:
  `E[X²] · E|X| ≤ E|X|³`.
* `MeasureTheory.AEStronglyMeasurable.memLp_three_and_integral_abs_sub_integral_pow_three_le`: for
  an almost everywhere strongly measurable `X`, a bound `C` on the lower integral of `|X|³` gives a
  finite third moment and `E|X - E[X]|³ ≤ 8 C`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory.MemLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A real function with a finite third moment has an integrable cube. -/
private theorem integrable_pow_three {X : Ω → ℝ} (hX : MemLp X 3 μ) :
    Integrable (fun ω ↦ X ω ^ 3) μ :=
  (hX.integrable_norm_pow' (p := 3)).mono' (hX.aestronglyMeasurable.pow 3)
    (.of_forall fun ω ↦ by rw [norm_pow])

/-- The third moment about the origin of a real random variable with a finite third moment, in
terms of its third moment about the mean `m`, its variance and `m`:
`E[X³] = E[(X - m)³] + 3 m Var[X] + m³`. -/
theorem integral_pow_three_eq_integral_sub_pow_three_add {X : Ω → ℝ} (hX : MemLp X 3 μ) :
    ∫ ω, X ω ^ 3 ∂μ = ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 3 ∂μ +
      3 * (∫ ω, X ω ∂μ) * Var[X; μ] + (∫ ω, X ω ∂μ) ^ 3 := by
  set m := ∫ ω, X ω ∂μ
  have h2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hX1 : Integrable X μ := hX.integrable (by norm_num)
  have hc3 : Integrable (fun ω ↦ (X ω - m) ^ 3) μ := (hX.sub (memLp_const m)).integrable_pow_three
  -- `X³ - (X - m)³ = 3 m X² - 3 m² X + m³` has degree two.
  have hlin : Integrable (fun ω ↦ 3 * m * X ω ^ 2 - 3 * m ^ 2 * X ω) μ :=
    (h2.integrable_sq.const_mul _).sub (hX1.const_mul _)
  have hdiff : ∫ ω, (3 * m * X ω ^ 2 - 3 * m ^ 2 * X ω + m ^ 3) ∂μ =
      3 * m * ∫ ω, X ω ^ 2 ∂μ - 3 * m ^ 2 * m + m ^ 3 := by
    rw [integral_add hlin (integrable_const _),
      integral_sub (h2.integrable_sq.const_mul _) (hX1.const_mul _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hsplit : ∫ ω, X ω ^ 3 ∂μ = ∫ ω, (X ω - m) ^ 3 ∂μ +
      ∫ ω, (3 * m * X ω ^ 2 - 3 * m ^ 2 * X ω + m ^ 3) ∂μ := by
    have hq : Integrable (fun ω ↦ 3 * m * X ω ^ 2 - 3 * m ^ 2 * X ω + m ^ 3) μ :=
      hlin.add (integrable_const _)
    rw [← integral_add hc3 hq]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hvar : Var[X; μ] = ∫ ω, X ω ^ 2 ∂μ - m ^ 2 := variance_eq_sub h2
  rw [hsplit, hdiff, hvar]
  ring

/-- For a real random variable with a finite third moment on a probability space,
`E[X²] · E|X| ≤ E|X|³`. -/
theorem integral_sq_mul_integral_abs_le_integral_abs_pow_three {X : Ω → ℝ} (hX : MemLp X 3 μ) :
    (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, |X ω| ∂μ ≤ ∫ ω, |X ω| ^ 3 ∂μ := by
  set m := ∫ ω, |X ω| ∂μ
  have hm : 0 ≤ m := integral_nonneg fun ω => abs_nonneg (X ω)
  have h1 : Integrable (fun ω => |X ω|) μ := (hX.integrable (by norm_num)).abs
  have h2 : Integrable (fun ω => X ω ^ 2) μ :=
    (hX.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).integrable_sq
  have h3 : Integrable (fun ω => |X ω| ^ 3) μ := by
    simpa only [Real.norm_eq_abs] using hX.integrable_norm_pow' (p := 3)
  -- `(|X| - m)² (|X| + m) = |X|³ - m X² + (m³ - m² |X|)` is nonnegative
  have hexp (ω : Ω) : (|X ω| - m) ^ 2 * (|X ω| + m) =
      (|X ω| ^ 3 - m * X ω ^ 2) + (m ^ 3 - m ^ 2 * |X ω|) := by
    rw [← sq_abs (X ω)]
    ring
  have hA :
      ∫ ω, (|X ω| ^ 3 - m * X ω ^ 2) ∂μ = ∫ ω, |X ω| ^ 3 ∂μ - m * ∫ ω, X ω ^ 2 ∂μ := by
    rw [integral_sub h3 (h2.const_mul m), integral_const_mul]
  -- the second part integrates to `m³ - m² m = 0`
  have hB : ∫ ω, (m ^ 3 - m ^ 2 * |X ω|) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (h1.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  have hnonneg := integral_nonneg (μ := μ) fun ω =>
    mul_nonneg (sq_nonneg (|X ω| - m)) (add_nonneg (abs_nonneg (X ω)) hm)
  simp only [hexp] at hnonneg
  rw [integral_add (by fun_prop) (by fun_prop), hA, hB] at hnonneg
  nlinarith

end MeasureTheory.MemLp

namespace MeasureTheory

/-- Let `X` be an almost everywhere strongly measurable real function on a probability space. If the
lower integral of `|X|³` is at most `C`, then `X` has a finite third moment, and its third absolute
central moment is at most `8 C`. -/
theorem AEStronglyMeasurable.memLp_three_and_integral_abs_sub_integral_pow_three_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {C : ℝ≥0} (hC : ∫⁻ ω, ‖X ω‖ₑ ^ 3 ∂μ ≤ C) :
    MemLp X 3 μ ∧ ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ 3 ∂μ ≤ 8 * C := by
  constructor
  · have h : ∫⁻ ω, ‖X ω‖ₑ ^ (3 : ℝ) ∂μ < ⊤ := by
      simpa only [ENNReal.rpow_ofNat] using hC.trans_lt ENNReal.coe_lt_top
    simpa only [ENNReal.ofReal_ofNat] using
      hX.memLp_ofReal_of_lintegral_rpow_eNorm_lt_top (by norm_num) h
  -- The mean oscillation bound with exponent `3`, on the whole space and about the constant `0`.
  have hosc := TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul (μ := μ)
    (s := Set.univ) (f := X) (γ := 3) (measure_ne_top _ _) (by norm_num) (by simpa using hX) 0
  simp only [Measure.restrict_univ, average_eq_integral, sub_zero, ENNReal.rpow_ofNat] at hosc
  have h := integral_norm_rpow_eq_toReal_lintegral_enorm
    (hX.sub (aestronglyMeasurable_const (b := ∫ ω, X ω ∂μ))) (r := 3) (by norm_num)
  simp only [Pi.sub_apply, Real.norm_eq_abs, Real.rpow_ofNat, ENNReal.rpow_ofNat] at h
  rw [h]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((hosc.trans (mul_le_mul_right hC _)).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
  norm_num

end MeasureTheory
