/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecificLimits.SqrtFactorial
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# The generating function of the Hermite functions

The Hermite functions `ψₙ(u) = Heₙ(u√2) e^{-u²/2} / √(n! √π)` (`TauCeti.hermiteFunction`) have
the exponential generating function

  `∑ₙ ψₙ(u) tⁿ / √n! = π^{-1/4} exp (-u²/2 + √2 t u - t²/2)`

for real `u` and complex `t` (`TauCeti.hasSum_hermiteFunction_mul_pow`). It is the exponential
generating function `∑ Heₙ(x) tⁿ / n! = exp (x t - t²/2)` of the probabilists' Hermite polynomials
(`Polynomial.hasSum_hermite_generating_function`) at `x = u√2`, multiplied by the Gaussian
envelope. The coefficients `tⁿ / √n!` are square-summable, so the right side is the vector
`∑ₙ (tⁿ / √n!) ψₙ` of `L²(ℝ)` (a coherent state of the harmonic oscillator).

The series may be integrated termwise against any square-integrable function `f`:

  `∑ₙ (∫ f ψₙ) tⁿ / √n! = ∫ f(u) π^{-1/4} exp (-u²/2 + √2 t u - t²/2) du`

(`TauCeti.hasSum_integral_mul_hermiteFunction_mul_pow`). Since the `ψₙ` are orthonormal,
`2 |f| |ψₙ| ≤ |f|² + ψₙ²` bounds each `∫ |f ψₙ|` by `(‖f‖₂² + 1) / 2`
(`TauCeti.integral_norm_mul_hermiteFunction_le`), and `∑ |t|ⁿ / √n!` converges
(`Real.summable_pow_div_sqrt_factorial`). Comparing the two sides as power series in `t`
computes integrals `∫ f ψₙ` from a single Gaussian integral; this is how the matrix elements of
the Schrödinger representation in the Hermite basis are obtained.

## References

* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §4-13.
-/

public section

open Complex MeasureTheory Polynomial
open scoped Nat

namespace TauCeti

/-- **Generating function of the Hermite functions.** For real `u` and complex `t`,
`∑ₙ ψₙ(u) tⁿ / √n! = π^{-1/4} exp (-u²/2 + √2 t u - t²/2)`. -/
theorem hasSum_hermiteFunction_mul_pow (u : ℝ) (t : ℂ) :
    HasSum (fun n : ℕ ↦ (hermiteFunction n u : ℂ) * (t ^ n / Real.sqrt (n ! : ℝ)))
      (cexp (-(u : ℂ) ^ 2 / 2 + Real.sqrt 2 * t * u - t ^ 2 / 2) /
        Real.sqrt (Real.sqrt Real.pi)) := by
  have h := (hasSum_hermite_generating_function ((u : ℂ) * Real.sqrt 2) t).mul_right
    (cexp (-(u : ℂ) ^ 2 / 2) / Real.sqrt (Real.sqrt Real.pi))
  convert h using 1
  · funext n
    have hf : (0 : ℝ) < n ! := by positivity
    have hs : Real.sqrt ((n ! : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (n ! : ℝ) * Real.sqrt (Real.sqrt Real.pi) :=
      Real.sqrt_mul hf.le _
    have hn : (Real.sqrt (n ! : ℝ) : ℂ) * Real.sqrt (n ! : ℝ) = n ! := by
      rw [← ofReal_mul, Real.mul_self_sqrt hf.le, ofReal_natCast]
    have hn0 : (Real.sqrt (n ! : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hf).ne'
    have hp0 : (Real.sqrt (Real.sqrt Real.pi) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 Real.pi_pos)).ne'
    have heval : aeval ((u : ℂ) * Real.sqrt 2) (hermite n) =
        ((aeval (u * Real.sqrt 2) (hermite n) : ℝ) : ℂ) := by
      rw [← ofReal_mul]
      exact aeval_algebraMap_apply ℂ (u * Real.sqrt 2) (hermite n)
    rw [hermiteFunction_def, hs, heval, ← hn]
    push_cast
    rw [neg_div]
    field_simp
  · rw [mul_div_assoc', ← Complex.exp_add]
    congr 2
    ring

/-- For a square-integrable `f`, `∫ |f ψₙ| ≤ (‖f‖₂² + 1) / 2`, uniformly in `n`. -/
theorem integral_norm_mul_hermiteFunction_le {f : ℝ → ℂ} (hfm : MemLp f 2) (n : ℕ) :
    ∫ u, ‖f u * hermiteFunction n u‖ ≤ ((∫ u, ‖f u‖ ^ 2) + 1) / 2 := by
  have hsq : Integrable fun u ↦ ‖f u‖ ^ 2 := 
    (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).1 hfm
  have hh : Integrable fun u ↦ hermiteFunction n u ^ 2 :=
    (memLp_two_hermiteFunction n).integrable_sq
  have hone : ∫ u, hermiteFunction n u ^ 2 = 1 := by
    simpa [sq] using integral_hermiteFunction_mul_hermiteFunction n n
  calc ∫ u, ‖f u * hermiteFunction n u‖
      ≤ ∫ u, (‖f u‖ ^ 2 + hermiteFunction n u ^ 2) / 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u ↦ norm_nonneg _)
          ((hsq.add hh).div_const 2) (Filter.Eventually.of_forall fun u ↦ ?_)
        have := two_mul_le_add_sq ‖f u‖ |hermiteFunction n u|
        rw [sq_abs] at this
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith
    _ = ((∫ u, ‖f u‖ ^ 2) + 1) / 2 := by
        rw [integral_div, integral_add hsq hh, hone]

/-- **Termwise integration of the Hermite generating function.** For a square-integrable `f` and
complex `t`, `∑ₙ (∫ f ψₙ) tⁿ / √n! = ∫ f(u) π^{-1/4} exp (-u²/2 + √2 t u - t²/2) du`. -/
theorem hasSum_integral_mul_hermiteFunction_mul_pow {f : ℝ → ℂ} (hfm : MemLp f 2) (t : ℂ) :
    HasSum (fun n : ℕ ↦ (∫ u, f u * hermiteFunction n u) * (t ^ n / Real.sqrt (n ! : ℝ)))
      (∫ u, f u * (cexp (-(u : ℂ) ^ 2 / 2 + Real.sqrt 2 * t * u - t ^ 2 / 2) /
        Real.sqrt (Real.sqrt Real.pi))) := by
  have hint (n : ℕ) : Integrable fun u ↦ f u * hermiteFunction n u :=
    hfm.integrable_mul (memLp_two_hermiteFunction n).ofReal
  have hsum : Summable fun n : ℕ ↦
      ∫ u, ‖f u * hermiteFunction n u * (t ^ n / Real.sqrt (n ! : ℝ))‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun u ↦ norm_nonneg _)
      (fun n ↦ ?_) ((Real.summable_pow_div_sqrt_factorial ‖t‖).mul_right
        (((∫ u, ‖f u‖ ^ 2) + 1) / 2))
    have hc : ‖t ^ n / (Real.sqrt (n ! : ℝ) : ℂ)‖ = ‖t‖ ^ n / Real.sqrt (n ! : ℝ) := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp_rw [norm_mul (f _ * _), hc]
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (integral_norm_mul_hermiteFunction_le hfm n)
      (by positivity)
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun n u ↦ f u * hermiteFunction n u * (t ^ n / Real.sqrt (n ! : ℝ)))
    (fun n ↦ (hint n).mul_const _) hsum
  have hl : (fun n : ℕ ↦ ∫ u, f u * hermiteFunction n u * (t ^ n / Real.sqrt (n ! : ℝ))) =
      fun n : ℕ ↦ (∫ u, f u * hermiteFunction n u) * (t ^ n / Real.sqrt (n ! : ℝ)) :=
    funext fun n ↦ integral_mul_const _ _
  have hr : (fun u ↦ ∑' n : ℕ, f u * hermiteFunction n u * (t ^ n / Real.sqrt (n ! : ℝ))) =
      fun u ↦ f u * (cexp (-(u : ℂ) ^ 2 / 2 + Real.sqrt 2 * t * u - t ^ 2 / 2) /
        Real.sqrt (Real.sqrt Real.pi)) := by
    funext u
    rw [← ((hasSum_hermiteFunction_mul_pow u t).mul_left (f u)).tsum_eq]
    exact tsum_congr fun n ↦ mul_assoc _ _ _
  rw [hl, hr] at h
  exact h

end TauCeti
