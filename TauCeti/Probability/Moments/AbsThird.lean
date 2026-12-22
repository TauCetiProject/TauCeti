/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Moments bounded by the third absolute moment

For a real random variable `X` with a finite third moment on a probability space,

    E[X²] · E|X| ≤ E|X|³.

It is a consequence of Lyapunov's inequality `‖X‖_p ≤ ‖X‖_q` for `p ≤ q`, but has a direct
proof: with `m = E|X|`,

    E|X|³ - E[X²] · m = E[(|X| - m)² (|X| + m)] ≥ 0,

since `E[m² (|X| - m)] = 0`. In Stein's method it turns a bound of the form
`2 E[X²] E|X| + E|X|³` on a single summand into `3 E|X|³`.

Centring costs at most a constant factor: `E|X - E[X]|³ ≤ 8 E|X|³`. So a bound on third absolute
moments, uniform over a family of laws, gives one on third absolute central moments.

For a law on `ℤ`, the change of variable `k ↦ (k - c) / d` also keeps the third absolute moment
bounded, in terms of `c` alone.

## Main results

* `MeasureTheory.MemLp.integral_sq_mul_integral_abs_le_integral_abs_pow_three`:
  `E[X²] · E|X| ≤ E|X|³`.
* `MeasureTheory.MemLp.integral_abs_sub_integral_pow_three_le`: `E|X - E[X]|³ ≤ 8 E|X|³`.
* `MeasureTheory.memLp_three_and_integral_abs_sub_integral_pow_three_le`: a bound `C` on the lower
  integral of `|X|³` gives a finite third moment and `E|X - E[X]|³ ≤ 8 C`.
* `MeasureTheory.lintegral_eNorm_pow_three_map_sub_ediv_le`: the third absolute moment of the image
  of a measure on `ℤ` under `k ↦ (k - c) / d`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace MeasureTheory.MemLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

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

/-- For a real random variable with a finite third moment on a probability space, the third
absolute central moment is controlled by the third absolute moment:
`E|X - E[X]|³ ≤ 8 E|X|³`. -/
theorem integral_abs_sub_integral_pow_three_le {X : Ω → ℝ} (hX : MemLp X 3 μ) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ 3 ∂μ ≤ 8 * ∫ ω, |X ω| ^ 3 ∂μ := by
  set m := ∫ ω, X ω ∂μ
  set M := ∫ ω, |X ω| ∂μ
  have hM : 0 ≤ M := integral_nonneg fun ω => abs_nonneg (X ω)
  have hmM : |m| ≤ M := abs_integral_le_integral_abs
  have h1 : Integrable (fun ω => |X ω|) μ := (hX.integrable (by norm_num)).abs
  have h3 : Integrable (fun ω => |X ω| ^ 3) μ := by
    simpa only [Real.norm_eq_abs] using hX.integrable_norm_pow' (p := 3)
  -- `|X - m|³ ≤ (|X| + M)³ ≤ 8 |X|³ + 12 M² (M - |X|)`, and the last term has mean zero.
  have hpt (ω : Ω) : |X ω - m| ^ 3 ≤ 8 * |X ω| ^ 3 + 12 * M ^ 2 * (M - |X ω|) := by
    have hle : |X ω - m| ≤ |X ω| + M := (abs_sub _ _).trans (by gcongr)
    have ha := abs_nonneg (X ω)
    calc |X ω - m| ^ 3 ≤ (|X ω| + M) ^ 3 := by gcongr
      _ ≤ _ := by
        nlinarith [mul_nonneg (add_nonneg ha hM) (sq_nonneg (|X ω| - M)),
          mul_nonneg ha (sq_nonneg (|X ω| - M)), mul_nonneg hM (sq_nonneg (|X ω| - M))]
  have hint : Integrable (fun ω => 12 * M ^ 2 * (M - |X ω|)) μ :=
    ((integrable_const M).sub h1).const_mul _
  have hzero : ∫ ω, 12 * M ^ 2 * (M - |X ω|) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub (integrable_const _) h1, integral_const, probReal_univ,
      one_smul, sub_self, mul_zero]
  refine (integral_mono_of_nonneg (.of_forall fun ω => by positivity)
    ((h3.const_mul 8).add hint) (.of_forall hpt)).trans_eq ?_
  rw [integral_add' (h3.const_mul 8) hint, hzero, add_zero, integral_const_mul]

end MeasureTheory.MemLp

namespace MeasureTheory

/-- If the lower integral of `|X|³` against a probability measure is at most `C`, then `X` has a
finite third moment, and its third absolute central moment is at most `8 C`. -/
theorem memLp_three_and_integral_abs_sub_integral_pow_three_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {C : ℝ≥0} (hC : ∫⁻ ω, ‖X ω‖ₑ ^ 3 ∂μ ≤ C) :
    MemLp X 3 μ ∧ ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ 3 ∂μ ≤ 8 * C := by
  have hmem : MemLp X 3 μ := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hX]
    simpa using hC.trans_lt ENNReal.coe_lt_top
  refine ⟨hmem, hmem.integral_abs_sub_integral_pow_three_le.trans ?_⟩
  have h := integral_norm_rpow_eq_toReal_lintegral_enorm hX (r := 3) (by norm_num)
  simp only [Real.norm_eq_abs, Real.rpow_ofNat, ENNReal.rpow_ofNat] at h
  rw [h]
  gcongr
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hC

/-- The third absolute moment of the image of a measure on `ℤ` under `k ↦ (k - c) / d` is bounded
in terms of `c`, the total mass and the third absolute moment of the measure. -/
theorem lintegral_eNorm_pow_three_map_sub_ediv_le (μ : Measure ℤ) (c d : ℤ) :
    ∫⁻ j, ‖(j : ℝ)‖ₑ ^ 3 ∂(μ.map fun k ↦ (k - c) / d) ≤
      4 * (∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ + ‖(c : ℝ)‖ₑ ^ 3 * μ Set.univ) := by
  have hpt (k : ℤ) : ‖(((k - c) / d : ℤ) : ℝ)‖ₑ ^ 3 ≤
      4 * (‖(k : ℝ)‖ₑ ^ 3 + ‖(c : ℝ)‖ₑ ^ 3) := by
    have h₁ : ‖(((k - c) / d : ℤ) : ℝ)‖ₑ ≤ ‖(k : ℝ)‖ₑ + ‖(c : ℝ)‖ₑ := by
      refine le_trans (eNorm_le_iff_norm_le.2 ?_) (eNorm_sub_le (E := ℝ))
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact_mod_cast Int.abs_ediv_le_abs (k - c) d
    have h₂ := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖(k : ℝ)‖ₑ ‖(c : ℝ)‖ₑ
      (by norm_num : (1 : ℝ) ≤ 3)
    norm_num at h₂
    exact (pow_le_pow_left h₁ 3).trans h₂
  rw [lintegral_map .of_discrete .of_discrete]
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_const_mul _ .of_discrete, lintegral_add_right _ measurable_const, lintegral_const]

end MeasureTheory
