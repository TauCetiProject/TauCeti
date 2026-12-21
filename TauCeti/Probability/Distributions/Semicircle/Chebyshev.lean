/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Probability.Distributions.Semicircle.PDF

/-!
# Chebyshev polynomials are orthonormal for the semicircle law

The standard semicircle law `semicircleReal 0 1` has density `(2π)⁻¹ √(4 - x²)` on `[-2, 2]`. The
substitution `x = 2 cos θ` turns it into the law `(2 / π) sin² θ dθ` on `[0, π]`
(`TauCeti.Probability.integral_semicircleReal_zero_one_eq_integral_cos`). The rescaled Chebyshev
polynomials of the second kind satisfy `Sₙ(2 cos θ) sin θ = sin (n + 1)θ`, so they are orthonormal
for the semicircle law (`TauCeti.Probability.integral_eval_S_mul_eval_S_semicircleReal`), and in
particular every `Sₙ` with `n ≠ 0` has mean zero.

## References

* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs
  35, Springer (2017), §5.1.
-/

public section

open MeasureTheory Real
open Polynomial Polynomial.Chebyshev
open scoped NNReal

namespace TauCeti.Probability

/-- Every real polynomial is integrable against a semicircle law. -/
theorem integrable_eval_semicircleReal (a : ℝ) (v : ℝ≥0) (p : ℝ[X]) :
    Integrable (fun x ↦ p.eval x) (semicircleReal a v) := by
  simp only [eval_eq_sum_range]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_semicircleReal a v k).const_mul _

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
    · have hs := mul_self_sqrt h0
      have hs0 := (sqrt_pos.2 h).ne'
      simp only [sqrt_inv]
      field_simp
      rw [sq, hs]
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
theorem integral_eval_S_semicircleReal (n : ℕ) :
    ∫ x, (S ℝ n).eval x ∂semicircleReal 0 1 = if n = 0 then 1 else 0 := by
  simpa using integral_eval_S_mul_eval_S_semicircleReal n 0

end TauCeti.Probability
