/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LocalPrimeSum
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram

/-!
# The reciprocal-prime cost of low columns in a theta lift

The second row of the lift diagram counts columns of heights `2` through `k + j * step`
(the current diagram rank), inclusive. The height-one block therefore does not enter the
reciprocal-prime cost of these columns, even at a place with a long first row.

The estimate is the low-column bound `New.Data.gammaPrime_mul_lowColumns_le` in
`New/UpperBound/Divisibility/JetExponent.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

namespace TauCeti.ThetaLift

open ComplexMultiplication OneSidedBound

/-- The reciprocal-prime cost of the columns of height at least two in a lift diagram is
at most `xb/(mp)` when `m` is positive, `4m ≤ x`, and the column budget `2b` covers
`(2j + 3)g` plus `κ` only if `1 < k`. The extra first-row columns `aτ` do not enter the bound. -/
theorem localPrimeSum_inv_mul_rowLen_liftDiagram_one_le {d : ℕ} [Fact d.Prime]
    (p : ℕ) {k step j aτ κ g x b m : ℕ} (hm₀ : 0 < m) (hmx : 4 * m ≤ x)
    (hbudget : (if 1 < k then κ else 0) + (2 * j + 3) * g ≤ 2 * b) :
    localPrimeSum d p (fun n ↦ (n : ℝ)⁻¹) * (liftDiagram k step j aτ κ g).rowLen 1 ≤
      ((x : ℝ) * b) / ((m : ℝ) * p) := by
  have hrow : (liftDiagram k step j aτ κ g).rowLen 1 ≤ 2 * b := by
    by_cases h : 1 < k + j * step
    · have h' := rowLen_liftDiagram_le (aτ := aτ) (κ := κ) (g := g) (⟨1, h⟩ : Fin _)
      simp only [ite_eq_right (one_ne_zero : (1 : ℕ) ≠ 0), zero_add] at h'
      exact h'.trans hbudget
    · simp [rowLen_liftDiagram_eq_zero (Nat.le_of_not_gt h)]
  obtain rfl | hp := p.eq_zero_or_pos
  · simp
  have hmx' : 4 * (m : ℝ) ≤ x := by exact_mod_cast hmx
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm₀
  calc
    _ ≤ (2 / (p : ℝ)) * (2 * (b : ℝ)) := by
      rw [localPrimeSum_inv_eq_gammaPrime]
      exact mul_le_mul gammaPrime_le_two_div (by exact_mod_cast hrow)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (mul_pos hmpos hp')]
      calc
        _ = (4 * (m : ℝ)) * b := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmx' (by positivity)

end TauCeti.ThetaLift
