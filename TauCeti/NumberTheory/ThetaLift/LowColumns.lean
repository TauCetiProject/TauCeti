/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ReciprocalSum

/-!
# The reciprocal-prime cost of low columns in a theta lift

The lift diagram only records columns below the target rank. Among them the columns of
height at least two are counted by the second row. The height-one block therefore does not
enter the reciprocal-prime cost of these columns, even at a place with a long first row.

The estimate is the low-column bound `New.Data.gammaPrime_mul_lowColumns_le` in
`New/UpperBound/Divisibility/JetExponent.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

namespace TauCeti.ThetaLift

open OneSidedBound

/-- The reciprocal-prime cost of the columns of height at least two in a lift diagram is
at most `xb/(mp)`. The second row has length at most `κ + (2j + 3)g`, independently of the
number `aτ` of extra first-row columns. Both contributions are at most `b` under the stated
bounds, and the square bound on the chain length absorbs the resulting factor of four. -/
theorem localPrimeSum_inv_mul_rowLen_one_liftDiagram_le {d : ℕ} [Fact d.Prime]
    (p : ℕ) {k step j aτ κ g x b m : ℕ} (hx : 64 ≤ x) (hm₀ : 0 < m) (hm : m ^ 2 ≤ 4 * x)
    (hκ : κ ≤ b) (hg : (2 * j + 3) * g ≤ b) :
    localPrimeSum d p (fun n ↦ (n : ℝ)⁻¹) * (liftDiagram k step j aτ κ g).rowLen 1 ≤
      ((x : ℝ) * b) / ((m : ℝ) * p) := by
  have hrow : (liftDiagram k step j aτ κ g).rowLen 1 ≤ 2 * b := by
    by_cases h : 1 < k + j * step
    · have h' := rowLen_liftDiagram_le (aτ := aτ) (κ := κ) (g := g) (⟨1, h⟩ : Fin _)
      have hbase : (if 1 < k then κ else 0) ≤ b := by split <;> omega
      simp only [ite_eq_right (one_ne_zero : (1 : ℕ) ≠ 0), zero_add] at h'
      omega
    · simp [rowLen_liftDiagram_eq_zero (Nat.le_of_not_gt h)]
  have hx' : (64 : ℝ) ≤ x := by exact_mod_cast hx
  have hm' : (m : ℝ) ^ 2 ≤ 4 * (x : ℝ) := by exact_mod_cast hm
  have hmx : 4 * (m : ℝ) ≤ (x : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  obtain rfl | hp := p.eq_zero_or_pos
  · have h := mul_nonpos_of_nonpos_of_nonneg
      ((localPrimeSum_inv_le d 0).trans_eq (by simp))
      (Nat.cast_nonneg (α := ℝ) ((liftDiagram k step j aτ κ g).rowLen 1))
    simpa using h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm₀
  calc
    _ ≤ (2 / (p : ℝ)) * (2 * (b : ℝ)) := by
      exact mul_le_mul (localPrimeSum_inv_le d p) (by exact_mod_cast hrow)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (mul_pos hmpos hp')]
      calc
        _ = (4 * (m : ℝ)) * b := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmx (by positivity)

end TauCeti.ThetaLift
