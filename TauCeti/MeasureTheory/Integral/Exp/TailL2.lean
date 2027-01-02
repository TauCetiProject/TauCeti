/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# Exponential estimates for square-integrable tails

The weight `exp(-rate * s)` has exact `L²` norm `exp(-rate * a) / √(2 * rate)`
on the half-line above `a`. Cauchy–Schwarz therefore bounds any integral dominated by
that weight times a square-integrable density, including integrals over a finite part
of the half-line. In the `ℝ≥0`-valued form of weighted kernel bounds, the square of the weight
has finite lower Lebesgue integral on every right half-line.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

private theorem exp_neg_mul_sq (rate s : ℝ) :
    Real.exp (-rate * s) ^ 2 = Real.exp (-(2 * rate) * s) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- The exact `L²` norm of an exponentially decreasing weight on a right half-line. -/
theorem lpNorm_exp_neg_mul_Ioi {rate : ℝ} (hrate : 0 < rate) (a : ℝ) :
    lpNorm (fun s : ℝ ↦ Real.exp (-rate * s)) 2 (volume.restrict (Ioi a)) =
      Real.exp (-rate * a) / Real.sqrt (2 * rate) := by
  rw [lpNorm_two_eq_sqrt_integral_norm_sq
    (memLp_exp_neg_mul_Ioi hrate a 2 two_ne_zero).aestronglyMeasurable]
  simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, exp_neg_mul_sq]
  rw [integral_exp_mul_Ioi (by linarith : -(2 * rate) < 0)]
  have hexp : Real.exp (-(2 * rate) * a) = Real.exp (-rate * a) ^ 2 :=
    (exp_neg_mul_sq rate a).symm
  rw [neg_div_neg_eq, hexp, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- Cauchy–Schwarz on a right half-line with the exact exponentially decaying weight. The same
bound applies on any subset of the half-line. -/
theorem norm_setIntegral_le_exp_div_sqrt_mul_lpNorm_Ioi {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {rate a : ℝ} (hrate : 0 < rate)
    {S : Set ℝ} (hS : S ⊆ Ioi a) {f : ℝ → F} {g : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioi a)))
    (hdom : ∀ᵐ s ∂volume.restrict S, ‖g s‖ ≤ Real.exp (-rate * s) * ‖f s‖) :
    ‖∫ s in S, g s‖ ≤
      (Real.exp (-rate * a) / Real.sqrt (2 * rate)) * lpNorm f 2 (volume.restrict (Ioi a)) := by
  have hw := memLp_exp_neg_mul_Ioi hrate a 2 two_ne_zero
  have hh := hw.integrable_mul hf.norm
  have hsub : volume.restrict S ≤ volume.restrict (Ioi a) := Measure.restrict_mono hS le_rfl
  calc
    _ ≤ ∫ s in S, Real.exp (-rate * s) * ‖f s‖ :=
      norm_integral_le_of_norm_le (hh.mono_measure hsub) hdom
    _ ≤ ∫ s in Ioi a, Real.exp (-rate * s) * ‖f s‖ :=
      integral_mono_measure hsub (ae_of_all _ fun _ ↦ by positivity) hh
    _ ≤ _ := by
      simpa only [lpNorm_exp_neg_mul_Ioi hrate a, Real.norm_of_nonneg (Real.exp_pos _).le]
        using hw.integral_norm_mul_norm_le_lpNorm_mul_lpNorm hf

/-- **An exponentially decreasing weight is square-integrable on right half-lines**: for
`rate > 0`, the `ℝ≥0`-valued weight `w(x) = exp(-rate * x)` satisfies `∫_{(a, ∞)} w(x)² dx < ∞`.
This is the integrability hypothesis of weighted bounds `‖K(x, y)‖ ≤ c w(x) w(y)` on kernels. -/
theorem lintegral_Ioi_toNNReal_exp_neg_mul_sq_ne_top {rate : ℝ} (hrate : 0 < rate) (a : ℝ) :
    ∫⁻ x in Ioi a, ((Real.exp (-rate * x)).toNNReal : ℝ≥0∞) ^ 2 ≠ ∞ := by
  have h := (memLp_exp_neg_mul_Ioi hrate a 2 two_ne_zero).integrable_sq.lintegral_lt_top
  simp_rw [ENNReal.ofReal_pow (Real.exp_pos _).le] at h
  exact h.ne

end TauCeti
