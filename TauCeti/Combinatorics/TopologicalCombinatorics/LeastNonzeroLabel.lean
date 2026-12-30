/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Labelling
public import TauCeti.Combinatorics.TopologicalCombinatorics.Owners

/-!
# The labelling by the least nonzero coordinate

`leastNonzeroLabel x` is the least index `i` with `x i ≠ 0`. On the grid `simplexGrid n N` with
`N > 0` this is a Sperner labelling, so Sperner labellings exist exactly for `N > 0`
(`exists_isSpernerLabelling_iff`).

By Sperner's lemma every Sperner labelling has an odd number of fully labelled cells. For the
labelling by the least nonzero coordinate there is exactly one
(`fullyLabelledCells_leastNonzeroLabel`): the staircase from the corner `N • e_n` that takes its
steps in decreasing order. So the lower bound of one fully labelled cell given by Sperner's lemma
is attained in every dimension and for every subdivision.

For `n > 0` the Sperner condition cannot be dropped, not even at a single grid point: changing the
label of the corner `N • e_n` leaves no fully labelled cell
(`fullyLabelledCells_update_leastNonzeroLabel`).
-/

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ}

/-- The least index `i` with `x i ≠ 0`, and the last index if `x = 0`. -/
def leastNonzeroLabel (x : Fin (n + 1) → ℤ) : Fin (n + 1) :=
  ({i | x i ≠ 0} : Finset (Fin (n + 1))).inf id

/-- The label of `x` is `i` when the coordinates before `i` vanish and the coordinate `i` does not;
the condition at `i` is void at the last index, which is also the label of `0`. -/
theorem leastNonzeroLabel_eq_iff {x : Fin (n + 1) → ℤ} {i : Fin (n + 1)} :
    leastNonzeroLabel x = i ↔ (∀ j < i, x j = 0) ∧ (x i = 0 → i = Fin.last n) := by
  have hlt : ∀ j < leastNonzeroLabel x, x j = 0 := fun j hj => by
    by_contra h
    exact (inf_le (f := id) (mem_filter.2 ⟨mem_univ j, h⟩)).not_gt hj
  have hlast : x (leastNonzeroLabel x) = 0 → leastNonzeroLabel x = Fin.last n := fun h => by
    rcases ({i | x i ≠ 0} : Finset (Fin (n + 1))).eq_empty_or_nonempty with h0 | h0
    · rw [leastNonzeroLabel, h0, inf_empty, Fin.top_eq_last]
    · obtain ⟨j, hj, hj'⟩ := exists_mem_eq_inf _ h0 id
      rw [leastNonzeroLabel, hj'] at h
      exact absurd h (mem_filter.1 hj).2
  refine ⟨fun h => h ▸ ⟨hlt, hlast⟩, fun ⟨h, h'⟩ => ?_⟩
  rcases lt_trichotomy (leastNonzeroLabel x) i with hi | hi | hi
  · exact absurd (hlast (h _ hi)) (hi.trans_le (Fin.le_last i)).ne
  · exact hi
  · exact absurd (h' (hlt i hi)) (hi.trans_le (Fin.le_last _)).ne

/-- The label of `x` is the last index when all other coordinates vanish. -/
theorem leastNonzeroLabel_eq_last_iff {x : Fin (n + 1) → ℤ} :
    leastNonzeroLabel x = Fin.last n ↔ ∀ i ≠ Fin.last n, x i = 0 := by
  simp [leastNonzeroLabel_eq_iff, Fin.lt_last_iff_ne_last]

/-- The label of the zero vector is the last index. -/
@[simp] theorem leastNonzeroLabel_zero : leastNonzeroLabel (0 : Fin (n + 1) → ℤ) = Fin.last n := by
  simp [leastNonzeroLabel_eq_last_iff]

/-- The coordinate of `x` at its label vanishes only for `x = 0`. -/
theorem apply_leastNonzeroLabel_eq_zero_iff {x : Fin (n + 1) → ℤ} :
    x (leastNonzeroLabel x) = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨hlt, hlast⟩ := leastNonzeroLabel_eq_iff.1 (rfl : leastNonzeroLabel x = _)
  funext i
  rcases (Fin.le_last i).lt_or_eq with hi | rfl
  · exact hlt i (hlast h ▸ hi)
  · exact hlast h ▸ h

/-- Among the vectors with coordinate sum `a`, only `a • e_n` has the last index as its label. -/
theorem leastNonzeroLabel_eq_last_iff_eq_single {x : Fin (n + 1) → ℤ} {a : ℤ}
    (hsum : ∑ i, x i = a) :
    leastNonzeroLabel x = Fin.last n ↔ x = Pi.single (Fin.last n) a := by
  rw [leastNonzeroLabel_eq_last_iff]
  refine ⟨fun h => ?_, fun h i hi => by simp [h, hi]⟩
  rw [Fintype.sum_eq_single (Fin.last n) h] at hsum
  funext i
  by_cases hi : i = Fin.last n
  · simp [hi, hsum]
  · simp [hi, h i hi]

/-- For `N > 0` the labelling by the least nonzero coordinate is a Sperner labelling. -/
theorem isSpernerLabelling_leastNonzeroLabel (hN : 0 < N) :
    IsSpernerLabelling n N leastNonzeroLabel := by
  refine isSpernerLabelling_iff.2 fun x hx h => ?_
  rw [apply_leastNonzeroLabel_eq_zero_iff] at h
  have := (mem_simplexGrid.1 hx).2
  simp [h] at this
  omega

/-- The `N`-th subdivision of the simplex has a Sperner labelling exactly when `N > 0`: for `N = 0`
the only grid point is `0`, at which no label is allowed. -/
theorem exists_isSpernerLabelling_iff : (∃ lab, IsSpernerLabelling n N lab) ↔ 0 < N := by
  refine ⟨fun ⟨lab, h⟩ => Nat.pos_of_ne_zero ?_,
    fun h => ⟨_, isSpernerLabelling_leastNonzeroLabel h⟩⟩
  rintro rfl
  exact isSpernerLabelling_iff.1 h 0 (by simp) rfl

/-- Along the staircase from `a • e_n` that takes its steps in decreasing order, the labels are
`n, n - 1, …, 0`. -/
@[simp] theorem leastNonzeroLabel_kuhnVertex_single_last_revPerm (a : ℤ) (t : Fin (n + 1)) :
    leastNonzeroLabel (kuhnVertex (Pi.single (Fin.last n) a) Fin.revPerm t) = t.rev := by
  rw [leastNonzeroLabel_eq_iff, kuhnVertex_revPerm]
  refine ⟨fun j hj => ?_, fun h => ?_⟩
  · simp [hj.ne, (hj.trans_le (Fin.le_last _)).ne]
  · by_contra hne
    simp [hne] at h

/-- The labelling by the least nonzero coordinate has exactly one fully labelled cell, the staircase
from the corner `N • e_n` that takes its steps in decreasing order. So the lower bound of one fully
labelled cell given by Sperner's lemma is attained for all `n` and all `N > 0`. -/
theorem fullyLabelledCells_leastNonzeroLabel (hN : 0 < N) :
    fullyLabelledCells n N leastNonzeroLabel =
      {(Pi.single (Fin.last n) (N : ℤ), Fin.revPerm)} := by
  ext c
  rw [mem_fullyLabelledCells, mem_singleton]
  constructor
  · rintro ⟨hc, hinj⟩
    -- the vertex labelled `n` is the corner, which lies in only one cell
    obtain ⟨t, ht⟩ := Finite.surjective_of_injective hinj (Fin.last n)
    refine (single_last_mem_kuhnCellVertices_iff hc).1 (mem_kuhnCellVertices.2 ⟨t, ?_⟩)
    exact (leastNonzeroLabel_eq_last_iff_eq_single
      (mem_simplexGrid.1 (mem_kuhnCells_iff_forall_mem.1 hc t)).2).1 ht
  · rintro rfl
    refine ⟨single_last_revPerm_mem_kuhnCells hN, ?_⟩
    simpa only [leastNonzeroLabel_kuhnVertex_single_last_revPerm] using Fin.rev_injective

/-- Along the staircase from `a • e_n` that takes its steps in decreasing order, the vertex with
owner `p` has the label `p.rev`. So when all agents use the labelling by the least nonzero
coordinate, the agent `p` gets the label `n - p` in the only fully labelled cell. -/
@[simp] theorem leastNonzeroLabel_kuhnVertexByOwner_single_last_revPerm (a : ℤ)
    (p : Fin (n + 1)) :
    leastNonzeroLabel (kuhnVertexByOwner (Pi.single (Fin.last n) a) Fin.revPerm p) = p.rev := by
  rw [kuhnVertexByOwner_eq, kuhnOwner_single_last, sub_zero,
    leastNonzeroLabel_kuhnVertex_single_last_revPerm]

/-- Sperner's lemma can fail when the Sperner condition is violated at a single grid point. Changing
the label of the corner `N • e_n` to any `i ≠ n` in the labelling by the least nonzero coordinate
leaves the label `n` unused, so that no cell is fully labelled. -/
theorem fullyLabelledCells_update_leastNonzeroLabel {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    fullyLabelledCells n N
      (Function.update leastNonzeroLabel (Pi.single (Fin.last n) (N : ℤ)) i) = ∅ := by
  refine fullyLabelledCells_eq_empty_of_forall_ne (i := Fin.last n) fun x hx => ?_
  by_cases h : x = Pi.single (Fin.last n) (N : ℤ)
  · simpa [h] using hi
  · rw [Function.update_of_ne h]
    exact mt (leastNonzeroLabel_eq_last_iff_eq_single (mem_simplexGrid.1 hx).2).1 h

end TauCeti.TopologicalCombinatorics
