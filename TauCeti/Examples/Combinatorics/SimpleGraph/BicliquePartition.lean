/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.BicliquePartition

/-!
# Examples of biclique decompositions of the complete graph

These examples exercise `TauCeti.IsBicliqueDecomposition` and the Graham–Pollak theorem
`TauCeti.card_le_of_isBicliqueDecomposition`, which says that a decomposition of the complete
graph on `n` vertices into `m` complete bipartite graphs has `n ≤ m + 1`.

* The stars. On the vertices `0, …, n`, the bicliques with sides `{k}` and `{k + 1, …, n}`, for
  `k < n`, form a decomposition (`TauCeti.Examples.BicliquePartition.isBicliqueDecomposition_star`).
  It has `n + 1` vertices and `n` bicliques, so the bound of the Graham–Pollak theorem is attained
  for every positive number of vertices.
* Degenerate cases. On at most one vertex the family of no bicliques is a decomposition, which
  for one vertex gives equality in the bound; on no vertices every family is a decomposition, so
  that the bound `0 ≤ m + 1` holds for every `m`.
* The triangle. A complete bipartite graph on three vertices misses one of the three edges, a
  decomposition of the triangle has at least two bicliques, and the two stars are one.
* Exactly one is not at least one. On four vertices the bicliques with sides `{0, 1}`, `{2, 3}`
  and `{0, 2}`, `{1, 3}` join any two distinct vertices, but they both join `0` to `3` and `1` to
  `2`, so they are not a decomposition. They are one fewer than the three bicliques that the
  Graham–Pollak theorem requires of a decomposition: the theorem concerns partitions of the edges,
  not covers.

## References

* Jiří Matoušek, *Thirty-three Miniatures: Mathematical and Algorithmic Applications of Linear
  Algebra*, Student Mathematical Library 53, American Mathematical Society, 2010, Miniature 8.
-/

public section

open Finset

namespace TauCeti.Examples.BicliquePartition

/-! ### The stars -/

/-- The stars: on the vertices `0, …, n`, the bicliques with sides `{k}` and `{k + 1, …, n}`, for
`k < n`, form a decomposition of the complete graph. Two vertices `u < v` are joined by the
biclique `k = u` only. -/
theorem isBicliqueDecomposition_star (n : ℕ) :
    IsBicliqueDecomposition (fun k : Fin n ↦ ({k.castSucc} : Finset (Fin (n + 1))))
      fun k ↦ Ioi k.castSucc := by
  rw [isBicliqueDecomposition_iff]
  refine ⟨fun k ↦ by simp, fun u v huv ↦ ?_⟩
  simp only [mem_singleton, mem_Ioi]
  obtain h | h := lt_or_gt_of_ne huv
  · refine ⟨u.castPred (Fin.ne_last_of_lt h), by simp [h], ?_⟩
    rintro k (⟨rfl, -⟩ | ⟨rfl, hk⟩)
    · simp
    · exact absurd (h.trans hk) (lt_irrefl _)
  · refine ⟨v.castPred (Fin.ne_last_of_lt h), by simp [h], ?_⟩
    rintro k (⟨rfl, hk⟩ | ⟨rfl, -⟩)
    · exact absurd (h.trans hk) (lt_irrefl _)
    · simp

-- The bound of the Graham–Pollak theorem is attained: the complete graph on `n + 1` vertices has
-- a decomposition into `n` bicliques.
example (n : ℕ) : ∃ X Y : Fin n → Finset (Fin (n + 1)), IsBicliqueDecomposition X Y :=
  ⟨_, _, isBicliqueDecomposition_star n⟩

/-! ### Degenerate cases -/

-- On at most one vertex there is no edge, and the family of no bicliques is a decomposition. For
-- one vertex this gives equality in the bound, `1 = 0 + 1`.
example {V : Type*} [Subsingleton V] (X Y : Fin 0 → Finset V) : IsBicliqueDecomposition X Y :=
  isBicliqueDecomposition_iff.mpr
    ⟨fun k ↦ k.elim0, fun u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩

-- On no vertices every family of bicliques is a decomposition, whatever their number `m`.
example {V : Type*} [IsEmpty V] {m : ℕ} (X Y : Fin m → Finset V) : IsBicliqueDecomposition X Y :=
  isBicliqueDecomposition_iff.mpr
    ⟨fun k ↦ by simp [eq_empty_of_isEmpty], fun u ↦ isEmptyElim u⟩

/-! ### The triangle -/

-- A complete bipartite graph on three vertices does not contain all three edges.
example (X Y : Finset (Fin 3)) (hXY : Disjoint X Y) :
    ¬∀ u v : Fin 3, u ≠ v → (u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y) := by
  revert X Y
  decide

-- Hence a decomposition of the triangle needs two bicliques; this is the Graham–Pollak theorem
-- for three vertices.
example {m : ℕ} {X Y : Fin m → Finset (Fin 3)} (h : IsBicliqueDecomposition X Y) : 2 ≤ m := by
  simpa using card_le_of_isBicliqueDecomposition h

-- Two bicliques suffice: the stars `{0}`, `{1, 2}` and `{1}`, `{2}`.
example : IsBicliqueDecomposition (fun k : Fin 2 ↦ ({k.castSucc} : Finset (Fin 3)))
    fun k ↦ Ioi k.castSucc :=
  isBicliqueDecomposition_star 2

/-! ### A double cover of the complete graph on four vertices -/

/-- The first sides `{0, 1}` and `{0, 2}` of two bicliques that cover the complete graph on four
vertices. -/
def coverLeft : Fin 2 → Finset (Fin 4) := ![{0, 1}, {0, 2}]

/-- The second sides `{2, 3}` and `{1, 3}` of two bicliques that cover the complete graph on four
vertices. -/
def coverRight : Fin 2 → Finset (Fin 4) := ![{2, 3}, {1, 3}]

-- The two sides of each biclique are disjoint.
example : ∀ k, Disjoint (coverLeft k) (coverRight k) := by decide

-- Any two distinct vertices are joined by at least one of the two bicliques.
example : ∀ u v : Fin 4, u ≠ v →
    ∃ k, (u ∈ coverLeft k ∧ v ∈ coverRight k) ∨ (v ∈ coverLeft k ∧ u ∈ coverRight k) := by
  decide

-- Both bicliques join `0` to `3`, and both join `1` to `2`.
example : ∀ k, (0 ∈ coverLeft k ∧ 3 ∈ coverRight k) ∧
    ((1 ∈ coverLeft k ∧ 2 ∈ coverRight k) ∨ (2 ∈ coverLeft k ∧ 1 ∈ coverRight k)) := by
  decide

-- So the two bicliques are not a decomposition: the biclique joining `0` to `3` is not unique.
example : ¬IsBicliqueDecomposition coverLeft coverRight := by
  intro h
  obtain ⟨k, -, hk⟩ := (isBicliqueDecomposition_iff.mp h).2 0 3 (by decide)
  exact absurd ((hk 0 (by decide)).trans (hk 1 (by decide)).symm) (by decide)

-- The Graham–Pollak theorem gives the same conclusion, since a decomposition of the complete
-- graph on four vertices has at least three bicliques.
example : ¬IsBicliqueDecomposition coverLeft coverRight := fun h ↦ by
  simpa using card_le_of_isBicliqueDecomposition h

end TauCeti.Examples.BicliquePartition
