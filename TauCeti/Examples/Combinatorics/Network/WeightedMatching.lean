/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.Network.MinCost.Assignment

/-!
# Examples of weighted bipartite matching

We use `TauCeti.IsWeightCover.isGreatest_isLeast` to certify both extrema in four
integer examples of Egerváry's theorem. These include unequal side sizes, distinct
optimal covers and a negative weight for which the empty matching beats every perfect matching.
-/

public section

namespace TauCeti.Examples.WeightedMatching

/-- For the rows `(2, 3)` and `(3, 1)`, swapping the two columns gives weight six.
Both constant splits of three as `3 + 0` and `2 + 1` give optimal covers. -/
theorem isGreatest_matchingWeight_square {w : Fin 2 → Fin 2 → ℤ} (hw : w = ![![2, 3], ![3, 1]]) :
    IsGreatest (Set.range (matchingWeight w)) 6 ∧ IsLeast (weightCoverTotals w) 6 ∧
      matchingWeight w (Equiv.swap 0 1).toPEquiv = 6 ∧
      IsWeightCover w (fun _ ↦ 3) 0 ∧ IsWeightCover w (fun _ ↦ 2) (fun _ ↦ 1) := by
  subst hw
  have hc : IsWeightCover ![![(2 : ℤ), 3], ![3, 1]] (fun _ ↦ 3) 0 := by
    simp [isWeightCover_iff, Fin.forall_fin_two]
  have hm : matchingWeight ![![(2 : ℤ), 3], ![3, 1]] (Equiv.swap 0 1).toPEquiv = 6 :=
    (matchingWeight_toPEquiv _ _).trans (by decide)
  exact and_assoc.1 ⟨hc.isGreatest_isLeast hm (by simp), hm, hc,
    by simp [isWeightCover_iff, Fin.forall_fin_two]⟩

/-- Against two columns of weights four and three, the single row should take the first.
The cost of covering it can be shared with that column. -/
theorem isGreatest_matchingWeight_row {w : Fin 1 → Fin 2 → ℤ} (hw : w = ![![4, 3]]) :
    IsGreatest (Set.range (matchingWeight w)) 4 ∧ IsLeast (weightCoverTotals w) 4 ∧
      matchingWeight w (PEquiv.single 0 0) = 4 ∧
      IsWeightCover w (fun _ ↦ 4) 0 ∧ IsWeightCover w (fun _ ↦ 3) ![1, 0] := by
  subst hw
  have hc : IsWeightCover ![![(4 : ℤ), 3]] (fun _ ↦ 4) 0 := by
    simp [isWeightCover_iff, Fin.forall_fin_two]
  have hm : matchingWeight ![![(4 : ℤ), 3]] (PEquiv.single 0 0) = 4 := by simp
  exact and_assoc.1 ⟨hc.isGreatest_isLeast hm (by simp), hm, hc,
    by simp [isWeightCover_iff, Fin.forall_fin_two]⟩

/-- On a single pair of weight `-1` the empty matching and the zero cover are optimal. Every
perfect matching loses one, and a negative left value would lower the total to `-1`. -/
theorem isGreatest_matchingWeight_neg_one_unit :
    IsGreatest (Set.range (matchingWeight (-1 : Unit → Unit → ℤ))) 0 ∧
      IsLeast (weightCoverTotals (-1 : Unit → Unit → ℤ)) 0 ∧
      matchingWeight (-1 : Unit → Unit → ℤ) ⊥ = 0 ∧ IsWeightCover (-1 : Unit → Unit → ℤ) 0 0 ∧
      (∀ σ : Unit ≃ Unit, matchingWeight (-1 : Unit → Unit → ℤ) σ.toPEquiv = -1) ∧
      ∃ u p : Unit → ℤ, (∀ j, 0 ≤ p j) ∧ (∀ i j, -1 ≤ u i + p j) ∧
        ∑ i, u i + ∑ j, p j = -1 := by
  have hc : IsWeightCover (-1 : Unit → Unit → ℤ) 0 0 := by simp [isWeightCover_iff]
  exact and_assoc.1 ⟨hc.isGreatest_isLeast (matchingWeight_bot _) (by simp), matchingWeight_bot _,
    hc, by simp, fun _ ↦ -1, 0, by simp, by simp, by simp⟩

/-- On the complete three-by-three graph of unit weights, the identity matching and
the cover charging each left vertex one attain the common value three. -/
theorem isGreatest_matchingWeight_one_fin_three :
    IsGreatest (Set.range (matchingWeight (1 : Fin 3 → Fin 3 → ℤ))) 3 ∧
      IsLeast (weightCoverTotals (1 : Fin 3 → Fin 3 → ℤ)) 3 ∧
      matchingWeight (1 : Fin 3 → Fin 3 → ℤ) (PEquiv.refl _) = 3 ∧
      IsWeightCover (1 : Fin 3 → Fin 3 → ℤ) 1 0 := by
  have hc : IsWeightCover (1 : Fin 3 → Fin 3 → ℤ) 1 0 := by simp [isWeightCover_iff]
  have hm : matchingWeight (1 : Fin 3 → Fin 3 → ℤ) (PEquiv.refl _) = 3 := by simp
  exact and_assoc.1 ⟨hc.isGreatest_isLeast hm (by simp), hm, hc⟩

end TauCeti.Examples.WeightedMatching
