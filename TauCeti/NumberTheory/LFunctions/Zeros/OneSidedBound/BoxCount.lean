/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
import TauCeti.NumberTheory.ThetaLift.LiftDiagram.BoxCount

/-!
# Box budget for admissible theta-lift diagrams

The logarithmic congruence deduction in a theta jet estimate depends on the total degree of the
products of minors. At a fixed lift step this degree is bounded by the number of places times
the number of source rows times twice the long order. The bound also applies after removing
the long columns at marked places. This is the box count used in
`New.Data.le_divisibilityBound` in `New/UpperBound/Divisibility/JetExponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Finset

namespace TauCeti.OneSidedBound.AdmissibleData

/-- Bound the total degree of the lift diagrams with the extra height-one block removed at
places in `S`. The cap uses the source rank `k + j * (5 * r + 1)`, which is strictly below
the target rank of the lift. Take `S = ∅` to bound the original jet degree. -/
theorem sum_card_liftDiagram_le {P : Parameters} {vacuumBound : NNReal} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ)
    {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    let r := (3 : ℕ) ^ D.e'
    let k := r + 1 - 2 ^ D.e
    let n := k + j * (5 * r + 1)
    (∑ τ : (ZMod (P.q₁ (22 * D.e)))ˣ,
      (ThetaLift.liftDiagram k (5 * r + 1) j
        (if τ ∉ S ∧ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 then x * D.b else 0)
        (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) (r ^ 8)).card) ≤
      Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * n * (2 * (x * D.b)) := by
  intro r k n
  calc
    _ ≤ ∑ _τ : (ZMod (P.q₁ (22 * D.e)))ˣ, n * (2 * (x * D.b)) := by
      refine sum_le_sum fun τ _ ↦ ?_
      let aτ := if ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 then x * D.b else 0
      let κ := if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁
      have hcard : (ThetaLift.liftDiagram k (5 * r + 1) j aτ κ (r ^ 8)).card ≤
          n * (2 * (x * D.b)) := by
        rw [YoungDiagram.card_eq_sum_range_rowLen _ (ThetaLift.colLen_zero_liftDiagram_le ..)]
        calc
          _ ≤ ∑ _i ∈ range n, 2 * (x * D.b) := sum_le_sum fun i _ ↦
            (D.rowLen_liftDiagram_le_row_budget τ hj i).1.trans
              (D.rowLen_liftDiagram_le_row_budget τ hj i).2
          _ = _ := by simp
      by_cases h : τ ∈ S
      · simp only [h, not_true_eq_false, false_and, ite_false]
        refine le_trans ?_ hcard
        rw [ThetaLift.card_liftDiagram_eq_add_card_liftDiagram_zero (aτ := aτ)]
        exact Nat.le_add_left _ _
      · simpa only [h, not_false_eq_true, true_and] using hcard
    _ = _ := by simp [mul_assoc]

end TauCeti.OneSidedBound.AdmissibleData
