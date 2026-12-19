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

/-!
# The second and first absolute moments against the third

For a real random variable `X` with a finite third moment on a probability space,

    E[X²] · E|X| ≤ E|X|³.

It is a consequence of Lyapunov's inequality `‖X‖_p ≤ ‖X‖_q` for `p ≤ q`, but has a direct
proof: with `m = E|X|`,

    E|X|³ - E[X²] · m = E[(|X| - m)² (|X| + m)] ≥ 0,

since `E[m² (|X| - m)] = 0`. In Stein's method it turns a bound of the form
`2 E[X²] E|X| + E|X|³` on a single summand into `3 E|X|³`.

## Main results

The finite-measure version multiplies the third moment by the total mass.

* `MeasureTheory.MemLp.integral_sq_mul_integral_abs_le_integral_abs_pow_three`:
  `E[X²] · E|X| ≤ E|X|³`.
-/

public section

open MeasureTheory

namespace MeasureTheory.MemLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- For a real random variable with a finite third moment, the product of the second and
first absolute moments is at most the total mass times the third absolute moment. -/
theorem integral_sq_mul_integral_abs_le_mass_mul_integral_abs_pow_three
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 3 μ) :
    (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, |X ω| ∂μ ≤ μ.real Set.univ * ∫ ω, |X ω| ^ 3 ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have hp : 0 < μ.real Set.univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ)
    (measure_ne_top _ _)
  set m := (∫ ω, |X ω| ∂μ) / μ.real Set.univ
  have hmμ : m * μ.real Set.univ = ∫ ω, |X ω| ∂μ := div_mul_cancel₀ _ hp.ne'
  have hm : 0 ≤ m := div_nonneg (integral_nonneg fun ω ↦ abs_nonneg (X ω)) hp.le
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
  -- the second part vanishes because m is the mean
  have hB : ∫ ω, (m ^ 3 - m ^ 2 * |X ω|) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (h1.const_mul _), integral_const_mul, integral_const,
      smul_eq_mul, ← hmμ]
    ring
  have hnonneg := integral_nonneg (μ := μ) fun ω =>
    mul_nonneg (sq_nonneg (|X ω| - m)) (add_nonneg (abs_nonneg (X ω)) hm)
  simp only [hexp] at hnonneg
  rw [integral_add (by fun_prop) (by fun_prop), hA, hB] at hnonneg
  rw [add_zero, sub_nonneg] at hnonneg
  rw [← hmμ, ← mul_assoc, mul_comm _ m, mul_comm (μ.real Set.univ)]
  exact mul_le_mul_of_nonneg_right hnonneg hp.le

/-- For a probability measure the total mass factor drops out. -/
theorem integral_sq_mul_integral_abs_le_integral_abs_pow_three [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 3 μ) :
    (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, |X ω| ∂μ ≤ ∫ ω, |X ω| ^ 3 ∂μ := by
  simpa only [probReal_univ, one_mul] using
    hX.integral_sq_mul_integral_abs_le_mass_mul_integral_abs_pow_three

end MeasureTheory.MemLp
