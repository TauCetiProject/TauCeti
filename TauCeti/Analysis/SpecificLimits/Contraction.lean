/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cumulative weights for a geometrically decreasing sequence

For a contracting error sequence, a power bound in terms of each step's cost gives a
power bound of the same order in terms of the cumulative cost. This passage from local to
cumulative weights occurs in the complexity analysis of adaptive finite element methods.
-/

public section

open Finset
open scoped ENNReal

namespace ENNReal

/-- If `e` decreases geometrically and `w i ^ s * e i ≤ A` at each step, then the same bound
holds with the cumulative weight through step `n`, up to a geometric series factor. For
`ρ < 1` this factor is finite. No positivity of the errors or weights is needed. -/
theorem sum_range_rpow_mul_le_of_le_mul {s : ℝ} (hs : 0 < s) {ρ A : ℝ≥0∞}
    {e w : ℕ → ℝ≥0∞} (he : ∀ i, e (i + 1) ≤ ρ * e i) (hw : ∀ i, w i ^ s * e i ≤ A)
    (n : ℕ) :
    (∑ i ∈ range (n + 1), w i) ^ s * e n ≤ ((1 - ρ ^ s⁻¹)⁻¹) ^ s * A := by
  have hroot (i : ℕ) : w i * (e i) ^ s⁻¹ ≤ A ^ s⁻¹ := by
    rw [le_rpow_inv_iff hs, mul_rpow_of_nonneg _ _ hs.le, rpow_inv_rpow hs.ne']
    exact hw i
  have hsum : (∑ i ∈ range (n + 1), w i) * (e n) ^ s⁻¹ ≤
      (∑ i ∈ range (n + 1), (ρ ^ s⁻¹) ^ i) * A ^ s⁻¹ := by
    induction n with
    | zero => simpa using hroot 0
    | succ n ih =>
      have hstep := rpow_le_rpow (he n) (inv_nonneg.mpr hs.le)
      rw [mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs.le)] at hstep
      rw [sum_range_succ w, add_mul, geom_sum_succ, add_mul, one_mul]
      refine add_le_add ?_ (hroot _)
      rw [mul_assoc]
      refine le_trans (mul_le_mul_right hstep _) ?_
      rw [mul_left_comm]
      exact mul_le_mul_right ih _
  rw [← tsum_geometric]
  apply (rpow_le_rpow_iff (inv_pos.mpr hs)).mp
  simp only [mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs.le), rpow_rpow_inv hs.ne']
  exact hsum.trans (mul_le_mul_left (_root_.sum_le_tsum _) _)

end ENNReal
