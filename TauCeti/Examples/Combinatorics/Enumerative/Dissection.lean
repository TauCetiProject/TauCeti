/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.Dissection.Count
public import TauCeti.Combinatorics.Enumerative.Dissection.BinaryTree
import TauCeti.Combinatorics.Tree.Plane.FussCatalan
import TauCeti.Combinatorics.Tree.Plane.STree.Series
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Prod

/-!
# Worked checks for dissections of a convex polygon

The regions of a dissection of the hexagon, the dissections of the square, and the first values of
the count of dissections. Then the plane tree of the dissection of the hexagon, the numbers of
`S`-dissections in two cases: with two-sided regions, `S = {1, 2}`, and into quadrilaterals,
`S = {3}`, and the binary trees of the two triangulations of the square.
-/

public section

namespace TauCeti.Examples.Dissection

open Finset Polygon

/-- The diagonals `(0, 2)` and `(0, 4)` dissect the hexagon into two triangles and a
quadrilateral. The numbers of sides are `3 + 4 + 3 = 6 + 2 * 2`. -/
theorem isDissection_and_regionVertices_hexagon :
    IsDissection 6 {(0, 2), (0, 4)} ∧
      regionVertices (N := 6) {(0, 2), (0, 4)} (0, 5) = {0, 4, 5} ∧
      regionVertices (N := 6) {(0, 2), (0, 4)} (0, 4) = {0, 2, 3, 4} ∧
      regionVertices (N := 6) {(0, 2), (0, 4)} (0, 2) = {0, 1, 2} := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> ext v <;> simp only [mem_regionVertices] <;> decide +revert

/-- This dissection of the hexagon is not a triangulation, since one of its regions has four
sides. -/
example : ¬IsTriangulation 6 {(0, 2), (0, 4)} := by
  decide

/-- The two diagonals of the square cross, so together they do not form a dissection. -/
example : ¬IsDissection 4 {(0, 2), (1, 3)} := by
  decide

/-- The three dissections of the square: the empty one and one for each diagonal. -/
example : IsDissection 4 ∅ ∧ IsDissection 4 {(0, 2)} ∧ IsDissection 4 {(1, 3)} := by
  decide

/-- The triangle, the square, the pentagon and the hexagon have `1`, `3`, `11` and `45`
dissections. -/
example :
    Nat.card {D // IsDissection 3 D} = 1 ∧ Nat.card {D // IsDissection 4 D} = 3 ∧
      Nat.card {D // IsDissection 5 D} = 11 ∧ Nat.card {D // IsDissection 6 D} = 45 := by
  refine ⟨(card_dissections 1).trans ?_, (card_dissections 2).trans ?_,
    (card_dissections 3).trans ?_, (card_dissections 4).trans ?_⟩ <;>
  simp [Nat.smallSchroder_succ_eq_largeSchroder_div_two, Nat.largeSchroder_succ,
    ← Nat.range_succ_eq_Iic, sum_range_succ]

/-- The dissection of the hexagon by the diagonals `(0, 2)` and `(0, 4)` is a `{2, 3}`-dissection
into three regions. -/
example : IsSDissection {2, 3} 6 {(0, 2), (0, 4)} 0 ∧
    regionCount (N := 6) {(0, 2), (0, 4)} 0 = 3 := by
  obtain ⟨hD, h₁, h₂, h₃⟩ := isDissection_and_regionVertices_hexagon
  refine ⟨isSDissection_zero_iff.2 ⟨hD, fun c hc ↦ ?_⟩, by rw [regionCount_zero]; decide⟩
  obtain rfl | rfl | rfl : c = (0, 2) ∨ c = (0, 4) ∨ c = (0, 5) := by
    simpa [isRootSide_iff_eq, or_assoc] using hc
  · exact ⟨2, by simp, by rw [h₃]; decide⟩
  · exact ⟨3, by simp, by rw [h₂]; decide⟩
  · exact ⟨2, by simp, by rw [h₁]; decide⟩

/-- An increasing list is the sorted list of its members. -/
theorem sort_toFinset_of_pairwise {n : ℕ} {l : List (Fin n)} (h : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l :=
  List.SortedLT.sort_toFinset (List.sortedLT_iff_pairwise.2 h)

/-- The tree of the dissection of the hexagon by the diagonals `(0, 2)` and `(0, 4)` has the word
`[2, 3, 2, 0, 0, 0, 0, 0]`: the root is the triangle `0, 4, 5`, its first child the quadrilateral
`0, 2, 3, 4`, and the first child of this vertex the triangle `0, 1, 2`. -/
example :
    (dissectionTree (N := 6) {(0, 2), (0, 4)} 0 (0, 5)).degrees = [2, 3, 2, 0, 0, 0, 0, 0] := by
  obtain ⟨hD, h₁, h₂, h₃⟩ := isDissection_and_regionVertices_hexagon
  have hside : ∀ i j : Fin 6, i.val + 1 = j.val →
      dissectionTree (N := 6) {(0, 2), (0, 4)} 0 (i, j) = .leaf () := fun i j h ↦ by
    rw [dissectionTree_of_isSide (isSide_iff.2 h), zero_apply, Function.iterate_zero_apply]
  have t₃ : dissectionTree (N := 6) {(0, 2), (0, 4)} 0 (0, 2) = .node () [.leaf (), .leaf ()] := by
    rw [dissectionTree_of_two_le hD (by decide), h₃,
      show ({0, 1, 2} : Finset (Fin 6)) = [0, 1, 2].toFinset from rfl,
      sort_toFinset_of_pairwise (by decide)]
    simp [List.consecutivePairs, hside]
  have t₂ : dissectionTree (N := 6) {(0, 2), (0, 4)} 0 (0, 4) =
      .node () [.node () [.leaf (), .leaf ()], .leaf (), .leaf ()] := by
    rw [dissectionTree_of_two_le hD (by decide), h₂,
      show ({0, 2, 3, 4} : Finset (Fin 6)) = [0, 2, 3, 4].toFinset from rfl,
      sort_toFinset_of_pairwise (by decide)]
    simp [List.consecutivePairs, hside, t₃]
  rw [dissectionTree_of_two_le hD (by decide), h₁,
    show ({0, 4, 5} : Finset (Fin 6)) = [0, 4, 5].toFinset from rfl,
    sort_toFinset_of_pairwise (by decide)]
  simp [List.consecutivePairs, hside, t₂]

/-- A second copy of the side `(0, 1)` of the triangle bounds a region with two sides. This gives a
`{1, 2}`-dissection of the triangle into two regions, although the triangle has no diagonals. It is
not a `{2}`-dissection. -/
example :
    IsSDissection {1, 2} 3 ∅ (Finsupp.single (0, 1) 1) ∧
      regionCount (N := 3) ∅ (Finsupp.single (0, 1) 1) = 2 ∧
        ¬IsSDissection {2} 3 ∅ (Finsupp.single (0, 1) 1) := by
  refine ⟨isSDissection_iff.2 ⟨isDissection_empty, fun c hc ↦ ?_, fun c hc ↦ ⟨2, by simp, ?_⟩,
    fun _ ↦ by simp⟩, by simp [regionCount_def], fun h ↦ ?_⟩
  · obtain rfl : c = (0, 1) := by simpa [Finsupp.single_apply, eq_comm] using hc
    exact Or.inr (Or.inl (isSide_iff.2 rfl))
  · obtain rfl : c = (0, Fin.last 2) := by simpa using hc
    rw [regionVertices_empty]
    rfl
  · simpa using (isSDissection_iff.1 h).2.2.2 (by simp)

/-- The words of length `n` with letters `0, 1, 2`, two letters `0` and sum `n - 1`, as a finite
type. -/
theorem card_word_one_two (n : ℕ) :
    Nat.card {w : Fin n → ℕ // (∀ i, w i = 0 ∨ w i ∈ ({1, 2} : Set ℕ)) ∧
        #{i | w i = 0} = 2 ∧ ∑ i, w i + 1 = n} =
      Fintype.card {w : Fin n → Fin 3 // #{i | w i = 0} = 2 ∧ ∑ i, (w i : ℕ) + 1 = n} := by
  rw [← Nat.card_eq_fintype_card]
  have hlt {w : Fin n → ℕ} (hw : ∀ i, w i = 0 ∨ w i ∈ ({1, 2} : Set ℕ)) (i : Fin n) : w i < 3 := by
    rcases hw i with h | h | h <;> simp_all
  exact Nat.card_congr
    { toFun w := ⟨fun i ↦ ⟨w.val i, hlt w.property.1 i⟩, by
        simpa only [Fin.ext_iff, Fin.val_zero] using w.property.2⟩
      invFun w := ⟨fun i ↦ w.val i, fun i ↦ by
          have := (w.val i).isLt
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega,
        by simpa only [Fin.ext_iff, Fin.val_zero] using w.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The triangle has `1`, `3`, `6`, `10` dissections into one triangle and `0`, `1`, `2`, `3`
regions with two sides: the two-sided regions are distributed over the three sides. -/
example : (List.range 4).map (fun r ↦
    Nat.card {p : Finset (Fin 3 × Fin 3) × (Fin 3 × Fin 3 →₀ ℕ) //
      IsSDissection {1, 2} 3 p.1 p.2 ∧ regionCount p.1 p.2 = r + 1}) = [1, 3, 6, 10] := by
  have h (r : ℕ) := (PlaneTree.mul_card_sTrees (S := {1, 2}) (2 + r) 2).trans
    (card_word_one_two (2 + r))
  have h₁ : Nat.card (PlaneTree.sTrees {1, 2} (2 + 1) 2) = 1 := by
    have := (h 1).trans (show _ = 3 by decide)
    omega
  have h₂ : Nat.card (PlaneTree.sTrees {1, 2} (2 + 2) 2) = 3 := by
    have := (h 2).trans (show _ = 12 by decide)
    omega
  have h₃ : Nat.card (PlaneTree.sTrees {1, 2} (2 + 3) 2) = 6 := by
    have := (h 3).trans (show _ = 30 by decide +kernel)
    omega
  have h₄ : Nat.card (PlaneTree.sTrees {1, 2} (2 + 4) 2) = 10 := by
    have := (h 4).trans (show _ = 60 by decide +kernel)
    omega
  simp only [card_sDissections {1, 2} (le_refl 2)]
  exact congr($h₁ :: $h₂ :: $h₃ :: $h₄ :: [])

/-- The dissections of the `(2r + 2)`-gon into `r` quadrilaterals are counted by the Fuss–Catalan
number `fussCatalan 3 r`: there are `1`, `3`, `12`, `55` for `r = 1, 2, 3, 4`. -/
example {r : ℕ} (hr : 1 ≤ r) :
    Nat.card {p : Finset (Fin (2 * r + 1 + 1) × Fin (2 * r + 1 + 1)) ×
        (Fin (2 * r + 1 + 1) × Fin (2 * r + 1 + 1) →₀ ℕ) //
          IsSDissection {3} (2 * r + 1 + 1) p.1 p.2 ∧ regionCount p.1 p.2 = r} =
      Nat.fussCatalan 3 r := by
  rw [card_sDissections {3} (by omega) r,
    ← PlaneTree.card_planeTree_count_degrees_eq_fussCatalan (by decide : 3 ≠ 0) r]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ ?_)
  rw [PlaneTree.mem_sTrees_iff, PlaneTree.isSTree_iff, PlaneTree.leafCount_def]
  simp only [Set.mem_singleton_iff]
  refine and_congr_right fun ht ↦ ?_
  have h₁ := PlaneTree.size_eq_mul_count_degrees_add_one ht
  have h₂ := PlaneTree.count_zero_degrees_eq ht
  omega

/-- The plane trees of the triangulations of the square by the diagonals `(0, 2)` and `(1, 3)`. -/
theorem dissectionTree_square :
    dissectionTree (N := 4) {(0, 2)} 0 (0, 3) =
        .node () [.node () [.leaf (), .leaf ()], .leaf ()] ∧
      dissectionTree (N := 4) {(1, 3)} 0 (0, 3) =
        .node () [.leaf (), .node () [.leaf (), .leaf ()]] := by
  have hside : ∀ (D : Finset (Fin 4 × Fin 4)) (i j : Fin 4), i.val + 1 = j.val →
      dissectionTree D 0 (i, j) = .leaf () := fun D i j h ↦ by
    rw [dissectionTree_of_isSide (isSide_iff.2 h), zero_apply, Function.iterate_zero_apply]
  have h₁ : regionVertices (N := 4) {(0, 2)} (0, 3) = [0, 2, 3].toFinset := by
    ext v; simp only [mem_regionVertices]; decide +revert
  have h₂ : regionVertices (N := 4) {(0, 2)} (0, 2) = [0, 1, 2].toFinset := by
    ext v; simp only [mem_regionVertices]; decide +revert
  have h₃ : regionVertices (N := 4) {(1, 3)} (0, 3) = [0, 1, 3].toFinset := by
    ext v; simp only [mem_regionVertices]; decide +revert
  have h₄ : regionVertices (N := 4) {(1, 3)} (1, 3) = [1, 2, 3].toFinset := by
    ext v; simp only [mem_regionVertices]; decide +revert
  constructor
  · have t : dissectionTree (N := 4) {(0, 2)} 0 (0, 2) = .node () [.leaf (), .leaf ()] := by
      rw [dissectionTree_of_two_le (by decide) (by decide), h₂,
        sort_toFinset_of_pairwise (by decide)]
      simp [List.consecutivePairs, hside]
    rw [dissectionTree_of_two_le (by decide) (by decide), h₁,
      sort_toFinset_of_pairwise (by decide)]
    simp [List.consecutivePairs, hside, t]
  · have t : dissectionTree (N := 4) {(1, 3)} 0 (1, 3) = .node () [.leaf (), .leaf ()] := by
      rw [dissectionTree_of_two_le (by decide) (by decide), h₄,
        sort_toFinset_of_pairwise (by decide)]
      simp [List.consecutivePairs, hside]
    rw [dissectionTree_of_two_le (by decide) (by decide), h₃,
      sort_toFinset_of_pairwise (by decide)]
    simp [List.consecutivePairs, hside, t]

/-- The diagonal `(0, 2)` of the square corresponds to the binary tree of `((xx)x)`, the diagonal
`(1, 3)` to the binary tree of `(x(xx))`. -/
example :
    (triangulationEquivBinaryTree 2 ⟨{(0, 2)}, by decide⟩).val =
        .node () (.node () .nil .nil) .nil ∧
      (triangulationEquivBinaryTree 2 ⟨{(1, 3)}, by decide⟩).val =
        .node () .nil (.node () .nil .nil) := by
  constructor <;> apply BinaryTree.toPlaneTree_injective <;>
    rw [toPlaneTree_triangulationEquivBinaryTree]
  · simpa using dissectionTree_square.1
  · simpa using dissectionTree_square.2

end TauCeti.Examples.Dissection
