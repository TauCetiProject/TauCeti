/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.MidpointRule
import TauCeti.Analysis.Convex.HermiteHadamard
import TauCeti.Analysis.Convex.Integral

/-!
# Composite rules for convex integrands

For a function convex on `[a, b]`, `a ≤ b`, and at least one panel, the composite midpoint rule
lies below the integral and the composite trapezoidal rule lies above it:

`midpointRule f n a b ≤ ∫ x in a..b, f x ≤ trapezoidal_integral f n a b`.

No differentiability is assumed. A function of class `C²` with nonnegative second derivative is
convex (`convexOn_of_deriv2_nonneg`), so this gives the signs of the two errors in that case,
in agreement with the mean value forms `TauCeti.exists_integral_sub_midpointRule_eq` and
`TauCeti.exists_trapezoidal_error_eq`.

On each panel, the two bounds are the two halves of the Hermite–Hadamard inequality
(`ConvexOn.sub_mul_le_intervalIntegral_midpoint` and
`ConvexOn.intervalIntegral_le_sub_mul_endpoints`); summing over the panels gives the composite
bounds.

## Main results

* `ConvexOn.midpointRule_le_intervalIntegral`: the midpoint rule is a lower bound.
* `ConvexOn.intervalIntegral_le_trapezoidal_integral`: the trapezoidal rule is an upper bound.

## References

* P. S. Bullen, *A Dictionary of Inequalities*, Chapter I, Theorem 9 (p. 29).
* C. P. Niculescu, L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed., Springer
  (2018), (1.32) (p. 60).
-/

public section

open MeasureTheory Set

namespace ConvexOn

variable {f : ℝ → ℝ} {a b h : ℝ} {n : ℕ}

/-- The `i`-th of `n` adjacent panels of width `h` starting at `a` lies in `[a, a + n h]`.
For `h < 0` the panel is empty. -/
private theorem Icc_panel_subset {i : ℕ} (hi : i < n) :
    Icc (a + i * h) (a + (i + 1) * h) ⊆ Icc a (a + n * h) := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [Icc_eq_empty (not_le.2 (by linarith))]
    exact empty_subset _
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  exact Icc_subset_Icc (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
    (by nlinarith [mul_le_mul_of_nonneg_right hi' hh])

/-- The integral of a convex function over `[a, a + n h]` is the sum of its integrals over the
`n` adjacent panels of width `h ≥ 0`. -/
private theorem intervalIntegral_eq_sum_panels (hf : ConvexOn ℝ (Icc a (a + n * h)) f)
    (hh : 0 ≤ h) :
    ∫ x in a..a + n * h, f x =
      ∑ i ∈ Finset.range n, ∫ x in a + i * h..a + (i + 1) * h, f x := by
  have hint (i : ℕ) (hi : i < n) :
      IntervalIntegrable f volume (a + (i : ℕ) * h) (a + ((i + 1 : ℕ) : ℝ) * h) := by
    rw [Nat.cast_succ, intervalIntegrable_iff_integrableOn_Icc_of_le (by nlinarith)]
    exact hf.integrableOn_Icc.mono_set (Icc_panel_subset hi)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ] at hsum
  exact hsum.symm

/-- **Composite midpoint rule for convex integrands.** For `f` convex on `[a, b]`, `a ≤ b` and
`0 < n` panels, the composite midpoint rule is at most the integral. -/
theorem midpointRule_le_intervalIntegral (hf : ConvexOn ℝ (Icc a b) f) (hab : a ≤ b)
    (hn : 0 < n) : TauCeti.midpointRule f n a b ≤ ∫ x in a..b, f x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h, rfl⟩ : ∃ h : ℝ, a + n * h = b :=
    ⟨(b - a) / n, by rw [mul_div_cancel₀ _ hnR.ne', add_sub_cancel]⟩
  have hh : 0 ≤ h := nonneg_of_mul_nonneg_right (by linarith) hnR
  rw [← TauCeti.sum_midpointRule_one_adjacent_intervals, intervalIntegral_eq_sum_panels hf hh]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [TauCeti.midpointRule_one]
  exact (hf.subset (Icc_panel_subset (Finset.mem_range.1 hi)) (convex_Icc _ _))
    |>.sub_mul_le_intervalIntegral_midpoint (by nlinarith)

/-- **Composite trapezoidal rule for convex integrands.** For `f` convex on `[a, b]`, `a ≤ b`
and `0 < n` panels, the integral is at most the composite trapezoidal rule. -/
theorem intervalIntegral_le_trapezoidal_integral (hf : ConvexOn ℝ (Icc a b) f)
    (hab : a ≤ b) (hn : 0 < n) : ∫ x in a..b, f x ≤ trapezoidal_integral f n a b := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h, rfl⟩ : ∃ h : ℝ, a + n * h = b :=
    ⟨(b - a) / n, by rw [mul_div_cancel₀ _ hnR.ne', add_sub_cancel]⟩
  have hh : 0 ≤ h := nonneg_of_mul_nonneg_right (by linarith) hnR
  rw [← sum_trapezoidal_integral_adjacent_intervals hn, intervalIntegral_eq_sum_panels hf hh]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [trapezoidal_integral_one, div_mul_eq_mul_div, mul_div_assoc]
  exact (hf.subset (Icc_panel_subset (Finset.mem_range.1 hi)) (convex_Icc _ _))
    |>.intervalIntegral_le_sub_mul_endpoints (by nlinarith)

end ConvexOn
