/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.RingTheory.Polynomial.Bernstein.CentralMoment
-- Proof-only: continuity of polynomials, compactness of `[0, 1]`, and nonnegativity of the
-- Bernstein basis.
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.SpecialFunctions.Bernstein

/-!
# Growth of the central moments of the Bernstein basis

The central moments `Tₙ,ₛ = ∑_{k ≤ n} (k - n X)ˢ bₙ,ₖ` of the Bernstein basis
(`TauCeti.bernsteinCentralMoment`) are polynomials in `n` of degree at most `⌊s/2⌋` whose
coefficients are polynomials in `X` that do not depend on `n`
(`TauCeti.exists_bernsteinCentralMoment_eq_sum`). Since these coefficients are bounded on the
compact interval `[0, 1]`, `|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` for all `n` and all `x ∈ [0, 1]`.

By Chebyshev's inequality with an even exponent, these bounds show that the Bernstein basis of
degree `n` concentrates on the nodes `k / n` near `x` faster than any power of `n`.

## Main statements

* `TauCeti.exists_abs_eval_bernsteinCentralMoment_le`: `|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` on `[0, 1]`.
* `TauCeti.exists_sum_sqrt_add_abs_pow_mul_eval_bernsteinPolynomial_le`:
  `∑_{ν ≤ n} (√n + |ν - n x|)²ˢ bₙ,ᵥ(x) ≤ A nˢ` on `[0, 1]`.
* `TauCeti.exists_pow_mul_sum_eval_bernsteinPolynomial_le`: for `δ > 0`,
  `∑_{|k/n - x| ≥ δ} bₙ,ₖ(x) ≤ A n⁻ˢ` on `[0, 1]`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, §1, Theorem 1.1, pp. 303-304, and (1.7), p. 304.
-/

public section

open Polynomial Finset

namespace TauCeti

/-- **The growth of the central moments.** For each `s` there is `Aₛ` with
`|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` for all `n` and all `x ∈ [0, 1]`. -/
theorem exists_abs_eval_bernsteinCentralMoment_le (s : ℕ) :
    ∃ A : ℝ, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(bernsteinCentralMoment ℝ n s).eval x| ≤ A * (n : ℝ) ^ (s / 2) := by
  obtain ⟨P, -, hT⟩ := exists_bernsteinCentralMoment_eq_sum ℝ s
  choose M hM using fun j ↦
    isCompact_Icc.exists_bound_of_continuousOn (P j).continuous.continuousOn (f := fun x ↦
      (P j).eval x) (s := Set.Icc (0 : ℝ) 1)
  refine ⟨1 + ∑ j ∈ range (s / 2 + 1), |M j|, fun n x hx ↦ ?_⟩
  have hA : 0 ≤ ∑ j ∈ range (s / 2 + 1), |M j| := sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases n.eq_zero_or_pos with rfl | hn
  · rcases s.eq_zero_or_pos with rfl | hs
    · simp only [bernsteinCentralMoment_zero_right, eval_one, abs_one, Nat.zero_div, pow_zero,
        mul_one]
      linarith
    · simp only [bernsteinCentralMoment_zero_left, zero_pow hs.ne', eval_zero, abs_zero]
      exact mul_nonneg (by linarith) (pow_nonneg (Nat.cast_nonneg 0) _)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  rw [hT n, eval_finsetSum]
  calc |∑ j ∈ range (s / 2 + 1), ((C ((n : ℝ) ^ j)) * P j).eval x|
      ≤ ∑ j ∈ range (s / 2 + 1), (n : ℝ) ^ (s / 2) * |M j| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
        simp only [eval_mul, eval_C, abs_mul, abs_pow, Nat.abs_cast]
        exact mul_le_mul (pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.1 (mem_range.1 hj)))
          ((Real.norm_eq_abs _ ▸ hM j x hx).trans (le_abs_self _)) (abs_nonneg _)
          (by positivity)
    _ ≤ (1 + ∑ j ∈ range (s / 2 + 1), |M j|) * (n : ℝ) ^ (s / 2) := by
        rw [← mul_sum, mul_comm]
        gcongr
        linarith

/-- **The even moments of the weight `√n + |ν - n x|`** with respect to the Bernstein basis are
`O(nˢ)`, uniformly in `x ∈ [0, 1]`. This weight bounds the derivatives of the Bernstein basis
(`bernsteinPolynomial.exists_abs_eval_iterate_derivative_le`). -/
theorem exists_sum_sqrt_add_abs_pow_mul_eval_bernsteinPolynomial_le (s : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ ν ∈ range (n + 1),
      (√n + |ν - n * x|) ^ (2 * s) * (bernsteinPolynomial ℝ n ν).eval x ≤ A * (n : ℝ) ^ s := by
  obtain ⟨A, hA⟩ := exists_abs_eval_bernsteinCentralMoment_le (2 * s)
  rw [Nat.mul_div_cancel_left s two_pos] at hA
  refine ⟨2 ^ (2 * s - 1) * (1 + |A|), by positivity, fun n x hx ↦ ?_⟩
  have hmoment := (le_abs_self _).trans (hA n x hx)
  rw [eval_bernsteinCentralMoment] at hmoment
  calc ∑ ν ∈ range (n + 1), (√n + |ν - n * x|) ^ (2 * s) * (bernsteinPolynomial ℝ n ν).eval x
      ≤ ∑ ν ∈ range (n + 1), 2 ^ (2 * s - 1) * ((n : ℝ) ^ s * (bernsteinPolynomial ℝ n ν).eval x +
          (ν - n * x) ^ (2 * s) * (bernsteinPolynomial ℝ n ν).eval x) := by
        refine sum_le_sum fun ν _ ↦ ?_
        rw [← add_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (bernsteinPolynomial.eval_nonneg n ν hx.1 hx.2)
        refine (add_pow_le (Real.sqrt_nonneg _) (abs_nonneg _) _).trans_eq ?_
        rw [pow_mul √n, Real.sq_sqrt n.cast_nonneg, (even_two_mul s).pow_abs]
    _ ≤ 2 ^ (2 * s - 1) * ((n : ℝ) ^ s * 1 + |A| * (n : ℝ) ^ s) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, bernsteinPolynomial.sum_eval]
        gcongr
        exact hmoment.trans (by gcongr; exact le_abs_self A)
    _ = 2 ^ (2 * s - 1) * (1 + |A|) * (n : ℝ) ^ s := by ring

/-- **The tail of the Bernstein basis.** For `δ > 0` and each `s`, the part of the Bernstein basis
of degree `n` carried by the nodes `k / n` at distance at least `δ` from `x` is `O(n⁻ˢ)`, uniformly
in `x ∈ [0, 1]`. -/
theorem exists_pow_mul_sum_eval_bernsteinPolynomial_le {δ : ℝ} (hδ : 0 < δ) (s : ℕ) :
    ∃ A : ℝ, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ s * ∑ k ∈ range (n + 1) with δ ≤ |((k : ℕ) : ℝ) / n - x|,
        (bernsteinPolynomial ℝ n k).eval x ≤ A := by
  obtain ⟨A, hA⟩ := exists_abs_eval_bernsteinCentralMoment_le (2 * s)
  refine ⟨max 1 (A / δ ^ (2 * s)), fun n x hx ↦ ?_⟩
  have hb (k : ℕ) : 0 ≤ (bernsteinPolynomial ℝ n k).eval x :=
    bernstein_nonneg.trans_eq (bernstein_apply_eq_eval n k ⟨x, hx⟩)
  rcases n.eq_zero_or_pos with rfl | hn
  · refine le_max_of_le_left ((mul_le_of_le_one_left (sum_nonneg fun k _ ↦ hb k)
      (pow_le_one₀ (by simp) (by simp))).trans ?_)
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦ hb k).trans_eq ?_
    exact bernsteinPolynomial.sum_eval ℝ 0 x
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_max_of_le_right ((le_div_iff₀ (by positivity)).2 ?_)
  -- Chebyshev's inequality with exponent `2 s`.
  have hcheb : (∑ k ∈ range (n + 1) with δ ≤ |((k : ℕ) : ℝ) / n - x|,
      (bernsteinPolynomial ℝ n k).eval x) * δ ^ (2 * s) ≤
        (bernsteinCentralMoment ℝ n (2 * s)).eval x / (n : ℝ) ^ (2 * s) := by
    rw [← sum_div_sub_pow_mul_eval_bernsteinPolynomial hn'.ne', sum_mul]
    refine (sum_le_sum fun k hk ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun k _ _ ↦ mul_nonneg ((even_two_mul s).pow_nonneg _) (hb k))
    rw [mul_comm, ← (even_two_mul s).pow_abs (_ - x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (mem_filter.1 hk).2 _) (hb k)
  have hT := (le_abs_self _).trans (hA n x hx)
  rw [Nat.mul_div_cancel_left s two_pos] at hT
  rw [mul_assoc]
  calc (n : ℝ) ^ s * _ ≤ (n : ℝ) ^ s * (A * (n : ℝ) ^ s / (n : ℝ) ^ (2 * s)) := by
        gcongr
        exact hcheb.trans (by gcongr)
    _ = A := by
        rw [two_mul, pow_add]
        field_simp

end TauCeti
