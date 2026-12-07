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

* `MeasureTheory.MemLp.integrable_abs_pow`: on a finite measure space, a real `X` in `Lᵖ` has
  an integrable `|X|ᵖ`, for a natural number `p`.
* `MeasureTheory.MemLp.integral_sq_mul_integral_abs_le_integral_abs_pow_three`:
  `E[X²] · E|X| ≤ E|X|³`.
-/

public section

open MeasureTheory

namespace MeasureTheory.MemLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- On a finite measure space, a real function in `Lᵖ`, for a natural number `p`, has an
integrable `p`-th absolute power `|X|ᵖ`. -/
theorem integrable_abs_pow [IsFiniteMeasure μ] {X : Ω → ℝ} {p : ℕ} (hX : MemLp X p μ) :
    Integrable (fun ω => |X ω| ^ p) μ := by
  simpa using hX.integrable_norm_pow'

/-- For a real random variable with a finite third moment on a probability space,
`E[X²] · E|X| ≤ E|X|³`. -/
theorem integral_sq_mul_integral_abs_le_integral_abs_pow_three [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 3 μ) :
    (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, |X ω| ∂μ ≤ ∫ ω, |X ω| ^ 3 ∂μ := by
  set m := ∫ ω, |X ω| ∂μ
  have hm : 0 ≤ m := integral_nonneg fun ω => abs_nonneg (X ω)
  have h1 : Integrable (fun ω => |X ω|) μ := (hX.integrable (by norm_num)).abs
  have h2 : Integrable (fun ω => X ω ^ 2) μ :=
    (hX.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).integrable_sq
  have h3 : Integrable (fun ω => |X ω| ^ 3) μ := hX.integrable_abs_pow (p := 3)
  -- `(|X| - m)² (|X| + m) = |X|³ - m X² + (m³ - m² |X|)` is nonnegative
  have hexp (ω : Ω) : (|X ω| - m) ^ 2 * (|X ω| + m) =
      (|X ω| ^ 3 - m * X ω ^ 2) + (m ^ 3 - m ^ 2 * |X ω|) := by
    rw [← sq_abs (X ω)]
    ring
  have hnonneg := integral_nonneg (μ := μ) fun ω =>
    mul_nonneg (sq_nonneg (|X ω| - m)) (add_nonneg (abs_nonneg (X ω)) hm)
  simp only [hexp] at hnonneg
  rw [integral_add (by fun_prop) (by fun_prop), integral_sub h3 (by fun_prop),
    integral_sub (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul,
    integral_const] at hnonneg
  simp only [probReal_univ, smul_eq_mul, one_mul] at hnonneg
  nlinarith

end MeasureTheory.MemLp
