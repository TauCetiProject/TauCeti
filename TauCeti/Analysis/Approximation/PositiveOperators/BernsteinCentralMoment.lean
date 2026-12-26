/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.Polynomial.Bernstein.CentralMoment
-- Proof-only: continuity of polynomials and compactness of `[0, 1]`.
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Growth of the central moments of the Bernstein basis

The central moments `Tₙ,ₛ = ∑_{k ≤ n} (k - n X)ˢ bₙ,ₖ` of the Bernstein basis
(`TauCeti.bernsteinCentralMoment`) are polynomials in `n` of degree at most `⌊s/2⌋` whose
coefficients are polynomials in `X` that do not depend on `n`
(`TauCeti.exists_bernsteinCentralMoment_eq_sum`). Since these coefficients are bounded on the
compact interval `[0, 1]`, `|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` for all `n` and all `x ∈ [0, 1]`.

## Main statements

* `TauCeti.exists_abs_eval_bernsteinCentralMoment_le`: `|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` on `[0, 1]`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, §1, Theorem 1.1, pp. 303-304.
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

end TauCeti
