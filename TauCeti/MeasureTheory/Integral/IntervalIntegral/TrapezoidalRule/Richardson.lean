/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.SimpsonRule
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Simpson's rule as Richardson extrapolation

If `T_n` is the composite trapezoidal rule with `n` subintervals, then `(4 T_{2n} - T_n) / 3`
is the composite Simpson rule with `n` panels. This identity is algebraic and applies to
arbitrary real-valued integrands and either orientation of the interval.

The panelwise comparison uses Mathlib's `sum_trapezoidal_integral_adjacent_intervals` and
Tau Ceti's `sum_simpsonRule_adjacent_intervals`.
-/

public section

open Finset

namespace TauCeti

/-- On one Simpson panel, compare the two half-panel trapezoids with the full-panel trapezoid. -/
private theorem simpsonRule_one_eq_trapezoids (f : ℝ → ℝ) (a h : ℝ) :
    simpsonRule f 1 a (a + 2 * h) =
      (4 * (trapezoidal_integral f 1 a (a + h) +
        trapezoidal_integral f 1 (a + h) (a + 2 * h)) -
        trapezoidal_integral f 1 a (a + 2 * h)) / 3 := by
  rw [simpsonRule_one]
  simp only [trapezoidal_integral_one]
  have hmid : (a + (a + 2 * h)) / 2 = a + h := by ring
  rw [hmid]
  ring

/-- The composite Simpson rule is the first Richardson extrapolation of the trapezoidal rule
at mesh sizes `(b - a) / n` and `(b - a) / (2 * n)`. Both sides are zero for `n = 0`. -/
theorem simpsonRule_eq_trapezoidal_integral (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    simpsonRule f n a b =
      (4 * trapezoidal_integral f (2 * n) a b - trapezoidal_integral f n a b) / 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trapezoidal_integral]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨h, rfl⟩ : ∃ h : ℝ, b = a + n * (2 * h) :=
    ⟨(b - a) / (2 * n), by field_simp; ring⟩
  -- Group the refined trapezoids in pairs, one pair for each Simpson panel.
  have hfine := sum_trapezoidal_integral_adjacent_intervals
    (f := f) (a := a) (h := h) (N := 2 * n) (Nat.mul_pos (by decide) hn)
  have hend : a + ((2 * n : ℕ) : ℝ) * h = a + n * (2 * h) := by push_cast; ring
  rw [hend, sum_range_mul_eq_sum_sum] at hfine
  simp only [sum_range_succ _ 1, sum_range_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at hfine
  rw [← sum_simpsonRule_adjacent_intervals, ← hfine,
    ← sum_trapezoidal_integral_adjacent_intervals hn, mul_sum, ← sum_sub_distrib,
    div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  have hleft : a + 2 * j * h = a + j * (2 * h) := by ring
  have hmid : a + (2 * j + 1) * h = (a + j * (2 * h)) + h := by ring
  have hright : a + (2 * j + 1 + 1) * h = a + (j + 1) * (2 * h) := by ring
  have hpanel : a + (j + 1) * (2 * h) = (a + j * (2 * h)) + 2 * h := by ring
  rw [hleft, hmid, hright, hpanel, ← div_eq_mul_inv]
  exact simpsonRule_one_eq_trapezoids f (a + j * (2 * h)) h

end TauCeti
