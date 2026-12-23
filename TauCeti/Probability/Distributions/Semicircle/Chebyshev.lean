/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Dilated
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Probability.Distributions.Semicircle.PDF

/-!
# Chebyshev polynomials are orthonormal for the semicircle law

The standard semicircle law `semicircleReal 0 1` has density `(2π)⁻¹ √(4 - x²)` on `[-2, 2]`. The
substitution `x = 2 cos θ` turns it into the law `(2 / π) sin² θ dθ` on `[0, π]`
(`TauCeti.Probability.integral_semicircleReal_zero_one_eq_integral_cos`). The rescaled Chebyshev
polynomials of the second kind satisfy `Sₙ(2 cos θ) sin θ = sin (n + 1)θ`, so they are orthonormal
for the semicircle law (`TauCeti.Probability.integral_eval_S_mul_eval_S_semicircleReal`), and in
particular every `Sₙ` with `n ≠ 0` has mean zero. Since `Cₙ' = n Sₙ₋₁`, the integral of `p' Sₖ` for
a real polynomial `p` is a multiple of the coefficient of `cos (k + 1)θ` in `p(2 cos θ)`
(`TauCeti.Probability.integral_eval_derivative_mul_eval_S_semicircleReal`).

## References

* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs
  35, Springer (2017), §5.1.
-/

public section

open MeasureTheory Real
open Polynomial Polynomial.Chebyshev

namespace TauCeti.Probability

/-- **The semicircle law in the angular variable.** Under `x = 2 cos θ` the standard semicircle law
becomes `(2 / π) sin² θ dθ` on `[0, π]`. -/
theorem integral_semicircleReal_zero_one_eq_integral_cos (f : ℝ → ℝ) :
    ∫ x, f x ∂semicircleReal 0 1 = 2 / π * ∫ θ in (0 : ℝ)..π, f (2 * cos θ) * sin θ ^ 2 := by
  have hscale : semicircleReal 0 1 = semicircleMeasure.map (2 * ·) := by
    simp [semicircleReal_def]
  have hweight : ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * f (2 * x) =
      ∫ x, (1 - x ^ 2) * f (2 * x) ∂measureT := by
    rw [integral_measureT]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hx
    have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · rw [sqrt_inv, eq_mul_inv_iff_mul_eq₀ (sqrt_pos.2 h).ne']
      linear_combination f (2 * x) * mul_self_sqrt h0
  rw [hscale, (measurableEmbedding_mulLeft₀ (two_ne_zero (α := ℝ))).integral_map,
    integral_semicircleMeasure_eq_intervalIntegral, smul_eq_mul]
  simp only [smul_eq_mul]
  rw [hweight, integral_measureT_eq_integral_cos]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [← sin_sq]
  ring

/-- **The rescaled Chebyshev polynomials of the second kind are orthonormal for the standard
semicircle law.** -/
@[simp]
theorem integral_eval_S_mul_eval_S_semicircleReal (m n : ℕ) :
    ∫ x, (S ℝ m).eval x * (S ℝ n).eval x ∂semicircleReal 0 1 = if m = n then 1 else 0 := by
  rw [integral_semicircleReal_zero_one_eq_integral_cos,
    ← two_div_pi_mul_integral_sin_succ_mul_sin_succ]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hm := S_two_mul_real_cos θ m
  have hn := S_two_mul_real_cos θ n
  push_cast at hm hn
  rw [← hm, ← hn]
  ring

/-- For the standard semicircle law, `S₀ = 1` has mean one and every other rescaled Chebyshev
polynomial of the second kind has mean zero. -/
@[simp]
theorem integral_eval_S_semicircleReal (n : ℕ) :
    ∫ x, (S ℝ n).eval x ∂semicircleReal 0 1 = if n = 0 then 1 else 0 := by
  simpa only [Nat.cast_zero, S_zero, eval_one, mul_one] using
    integral_eval_S_mul_eval_S_semicircleReal n 0

/-- The standard semicircle law reads off the coefficients of `p(2 cos θ) = a₀ + ∑ aₖ cos kθ` for a
real polynomial `p`: `∫ p' Sₖ dσ = (k + 1) aₖ₊₁ / 2`. Here `aₖ` is the Chebyshev coefficient of the
dilate `x ↦ p (2 x)`. -/
theorem integral_eval_derivative_mul_eval_S_semicircleReal (p : ℝ[X]) (k : ℕ) :
    ∫ x, (derivative p).eval x * (S ℝ k).eval x ∂semicircleReal 0 1 =
      (k + 1) * chebyshevCoeff (fun x ↦ p.eval (2 * x)) (k + 1) / 2 := by
  have hint (j : ℕ) : Integrable (fun x ↦ (S ℝ j).eval x * (S ℝ k).eval x)
      (semicircleReal 0 1) := by
    simpa only [eval_mul] using integrable_eval_semicircleReal 0 1 (S ℝ j * S ℝ k)
  rw [derivative_eq_sum_chebyshevS p (le_max_left p.natDegree (k + 1))]
  simp only [Finset.sum_mul, eval_finsetSum, eval_smul, smul_eq_mul, mul_assoc]
  rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
  simp only [integral_const_mul, integral_eval_S_mul_eval_S_semicircleReal]
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun hk ↦ by simp at hk)]
  simp

end TauCeti.Probability
