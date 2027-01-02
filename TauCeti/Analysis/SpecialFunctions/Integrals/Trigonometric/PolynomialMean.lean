/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Cos.Pow

/-!
# Weighted means of polynomials of a rotated cosine

For a real polynomial `p`, the integral `∫₀^π p(cos a · A + sin a · B · cos ψ) sin ψ ^ N dψ` is a
polynomial in `cos a`. With `A = cos b` and `B = sin b` the argument is the cosine of the angle,
on the unit sphere, between a fixed point at angle `b` from a pole and a point at angle `a` from
the pole, so the integral is a weighted mean of a zonal function over a parallel.

## Main results

* `Polynomial.exists_integral_eval_eq_eval_cos`: the weighted mean is a polynomial in `cos a`.
-/

public section

open Real

namespace Polynomial

/-- For a real polynomial `p`, reals `A`, `B` and `N : ℕ`, the weighted mean
`∫₀^π p(cos a · A + sin a · B · cos ψ) sin ψ ^ N dψ` is a polynomial in `cos a`: the odd powers of
`cos ψ` integrate to zero, and the even powers of `sin a` are polynomials in `cos a`. For
`A = cos b`, `B = sin b` this is the mean of `p(⟪ζ, ·⟫)` over a parallel of the sphere. -/
theorem exists_integral_eval_eq_eval_cos (p : ℝ[X]) (A B : ℝ) (N : ℕ) :
    ∃ P : ℝ[X], ∀ a : ℝ,
      ∫ ψ in (0 : ℝ)..π, p.eval (cos a * A + sin a * B * cos ψ) * sin ψ ^ N = P.eval (cos a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    refine ⟨P + Q, fun a ↦ ?_⟩
    rw [eval_add, ← hP, ← hQ, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [eval_add, add_mul]
  | monomial k c =>
    refine ⟨∑ j ∈ Finset.range (k + 1),
      C (c * B ^ j * A ^ (k - j) * k.choose j * ∫ ψ in (0 : ℝ)..π, cos ψ ^ j * sin ψ ^ N) *
        (X ^ (k - j) * (1 - X ^ 2) ^ (j / 2)), fun a ↦ ?_⟩
    have hexp (ψ : ℝ) : (monomial k c).eval (cos a * A + sin a * B * cos ψ) * sin ψ ^ N =
        ∑ j ∈ Finset.range (k + 1),
          (c * (sin a * B) ^ j * (cos a * A) ^ (k - j) * k.choose j) *
            (cos ψ ^ j * sin ψ ^ N) := by
      rw [eval_monomial, add_comm, add_pow, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    rcases j.even_or_odd' with ⟨i, rfl | rfl⟩
    · rw [Nat.mul_div_cancel_left _ two_pos, ← sin_sq, ← pow_mul]
      ring
    · rw [TauCeti.integral_cos_pow_odd_mul_sin_pow]
      ring

end Polynomial
