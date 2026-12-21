/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.MidpointRule
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.SimpsonRule
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.Basic
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Halving the step in the trapezoidal rule

For `n > 0`, doubling the number of subintervals in Mathlib's `trapezoidal_integral`
inserts the `n` sample points of `TauCeti.midpointRule` between the original nodes.
The refined trapezoidal rule is the average of the two original rules. Simpson's rule
weights the midpoint rule by `2 / 3` and the trapezoidal rule by `1 / 3`. Thus one
Richardson step on the two trapezoidal approximations gives `TauCeti.simpsonRule`.

`TauCeti.trapezoidal_two_mul_and_richardson` states both identities for any real function,
any panel count and either order of the endpoints. At zero panels all three rules vanish.
-/

public section

namespace TauCeti

/-- Simpson's rule gives twice the weight to the midpoint rule that it gives to the
trapezoidal rule on the same mesh. -/
theorem simpsonRule_eq_two_mul_midpointRule_add_trapezoidal_div_three
    (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    simpsonRule f n a b = (2 * midpointRule f n a b + trapezoidal_integral f n a b) / 3 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  obtain ⟨h, rfl⟩ : ∃ h : ℝ, a + n * h = b :=
    ⟨(b - a) / n, by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), add_sub_cancel]⟩
  rw [← sum_simpsonRule_adjacent_intervals, ← sum_midpointRule_one_adjacent_intervals,
    ← sum_trapezoidal_integral_adjacent_intervals hn]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [simpsonRule_one, midpointRule_one, trapezoidal_integral_one]
  ring

/-- Doubling the panel count averages the trapezoidal and midpoint rules, and Richardson
extrapolation of the two trapezoidal rules gives Simpson's rule. -/
theorem trapezoidal_two_mul_and_richardson (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    trapezoidal_integral f (2 * n) a b =
        (trapezoidal_integral f n a b + midpointRule f n a b) / 2 ∧
      (4 * trapezoidal_integral f (2 * n) a b - trapezoidal_integral f n a b) / 3 =
        simpsonRule f n a b := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hhalf : trapezoidal_integral f (2 * n) a b =
      (trapezoidal_integral f n a b + midpointRule f n a b) / 2 := by
    -- Index k represents node k + 1, so the even indices give the n midpoints.
    have hlen : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    rw [trapezoidal_integral, hlen, Finset.sum_range_two_mul_add_one,
      Nat.sub_one_add_one_eq_of_pos hn, trapezoidal_integral, midpointRule_def]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have heven (j : ℕ) : f (a + (2 * (j : ℝ) + 1) * (b - a) / (2 * n)) =
        f (a + (j + 1 / 2) * ((b - a) / n)) := congrArg f (by ring)
    have hodd (j : ℕ) : f (a + (2 * (j : ℝ) + 1 + 1) * (b - a) / (2 * n)) =
        f (a + ((j : ℝ) + 1) * (b - a) / n) := congrArg f (by ring)
    rw [Finset.sum_congr rfl (fun j _ ↦ heven j), Finset.sum_congr rfl (fun j _ ↦ hodd j)]
    ring
  refine ⟨hhalf, ?_⟩
  rw [hhalf, simpsonRule_eq_two_mul_midpointRule_add_trapezoidal_div_three]
  ring

/-- The trapezoidal rule with twice as many subintervals is the average of the original
trapezoidal rule and the midpoint rule on the same mesh. -/
theorem trapezoidal_two_mul_eq_add_midpointRule_div_two (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    trapezoidal_integral f (2 * n) a b =
      (trapezoidal_integral f n a b + midpointRule f n a b) / 2 :=
  (trapezoidal_two_mul_and_richardson f n a b).1

/-- One Richardson extrapolation of the trapezoidal rule gives Simpson's rule. -/
theorem four_mul_trapezoidal_two_mul_sub_div_three_eq_simpsonRule
    (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    (4 * trapezoidal_integral f (2 * n) a b - trapezoidal_integral f n a b) / 3 =
      simpsonRule f n a b :=
  (trapezoidal_two_mul_and_richardson f n a b).2

end TauCeti
