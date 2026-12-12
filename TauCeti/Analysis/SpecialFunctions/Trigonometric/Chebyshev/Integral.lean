/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Integrals of the Chebyshev polynomials over `[-1, 1]`

The Lebesgue integral over `[-1, 1]` of the Chebyshev polynomial `T_k` is `2/(1 − k²)` for even
`k` and `0` for odd `k`: an antiderivative of `T_k` is `T_{k+1}/(2(k+1)) − T_{k-1}/(2(k-1))`
for `k ≥ 2`, and `T_j(±1) = (±1)^j`. Consequently `2 |∫_{-1}^{1} T_{k+1}|` telescopes as
`f k − f (k + 1)` with `f k = 2/(2⌊k/2⌋ + 1)`, which bounds sums of these integrals, as in the
proof of the positivity of the Clenshaw–Curtis weights.

## Main results

* `TauCeti.integral_chebyshevT`: `∫_{-1}^{1} T_k = 2/(1 − k²)` for even `k` and `0` for odd `k`.
* `TauCeti.two_mul_abs_integral_chebyshevT_succ`: `2 |∫_{-1}^{1} T_{k+1}| = f k − f (k + 1)`
  with `f k = 2/(2⌊k/2⌋ + 1)`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 19,
  (19.6).
-/

public section

open Polynomial Real

namespace TauCeti

/-- **Integrals of the Chebyshev polynomials** (Trefethen, *ATAP*, (19.6)):
`∫_{-1}^{1} T_k = 2/(1 − k²)` for even `k` and `0` for odd `k`. -/
theorem integral_chebyshevT (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval x =
      if Even k then 2 / (1 - (k : ℝ) ^ 2) else 0 := by
  have hneg (j : ℕ) : (Chebyshev.T ℝ j).eval (-1) = (-1) ^ j := by
    have h := Chebyshev.T_real_cos π j
    rwa [cos_pi, Int.cast_natCast, cos_nat_mul_pi] at h
  match k with
  | 0 => norm_num
  | 1 => norm_num [integral_id]
  | m + 2 =>
    -- An antiderivative of `T_{m+2}` is `T_{m+3}/(2(m+3)) − T_{m+1}/(2(m+1))`.
    have hderiv (x : ℝ) : HasDerivAt (fun x ↦ (Chebyshev.T ℝ (m + 3 : ℕ)).eval x / (2 * (m + 3)) -
        (Chebyshev.T ℝ (m + 1 : ℕ)).eval x / (2 * (m + 1)))
        ((Chebyshev.T ℝ (m + 2 : ℕ)).eval x) x := by
      convert ((Polynomial.hasDerivAt (Chebyshev.T ℝ (m + 3 : ℕ)) x).div_const
        (2 * (m + 3 : ℝ))).sub ((Polynomial.hasDerivAt (Chebyshev.T ℝ (m + 1 : ℕ)) x).div_const
        (2 * (m + 1 : ℝ))) using 1
      have h := congrArg (eval x) (Chebyshev.two_mul_T_eq_U_sub_U ℝ (m : ℤ))
      rw [Chebyshev.T_derivative_eq_U, Chebyshev.T_derivative_eq_U]
      have h3 : (m : ℤ) + 3 - 1 = m + 2 := by ring
      have h1 : (m : ℤ) + 1 - 1 = m := by ring
      push_cast at h ⊢
      rw [h3, h1]
      simp only [eval_mul, eval_ofNat, eval_sub, eval_add, eval_natCast, eval_one] at h ⊢
      field_simp
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((Polynomial.continuous _).intervalIntegrable _ _), hneg, hneg]
    simp only [Chebyshev.T_eval_one]
    rcases Nat.even_or_odd m with hm | hm
    · have hm2 : Even (m + 2) := hm.add even_two
      rw [ite_eq_left hm2, (hm.add_odd (by decide : Odd 3)).neg_one_pow, (hm.add_one).neg_one_pow]
      have h1 : (1 : ℝ) - (m + 2) ^ 2 ≠ 0 := by nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
      push_cast
      field_simp
      ring
    · have hm2 : ¬Even (m + 2) := by simpa [Nat.even_add] using Nat.not_even_iff_odd.mpr hm
      rw [ite_eq_right hm2, (hm.add_odd (by decide : Odd 3)).neg_one_pow,
        (hm.add_odd odd_one).neg_one_pow]
      ring

/-- The integrals of the Chebyshev polynomials telescope: `2 |∫_{-1}^{1} T_{k+1}| = f k − f (k + 1)`
with `f k = 2/(2⌊k/2⌋ + 1)`. -/
theorem two_mul_abs_integral_chebyshevT_succ (k : ℕ) :
    2 * |∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ (k + 1 : ℕ)).eval x| =
      2 / (2 * (k / 2 : ℕ) + 1) - 2 / (2 * ((k + 1) / 2 : ℕ) + 1) := by
  rw [integral_chebyshevT]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hdiv : (2 * m + 1) / 2 = 2 * m / 2 := by omega
    rw [ite_eq_right (by simp), hdiv]
    simp
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hdiv' : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hden : (1 : ℝ) - (2 * m + 1 + 1) ^ 2 = -((2 * m + 1) * (2 * m + 3)) := by ring
    rw [ite_eq_left (by simp [Nat.even_add_one]), hdiv, hdiv']
    push_cast
    rw [hden, div_neg, abs_neg, abs_of_pos (by positivity)]
    field_simp
    ring

end TauCeti
