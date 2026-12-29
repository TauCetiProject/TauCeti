/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# The join of two graphs

The join `join G H` of graphs `G` on `V` and `H` on `W` is the graph on `V ⊕ W` obtained from the
disjoint union `G ⊕g H` by joining every vertex of `G` to every vertex of `H`. Its complement is
the disjoint union of the complements.

## Main definitions

* `SimpleGraph.join G H`: the join, `(G ⊕g H) ⊔ completeBipartiteGraph V W`, with a
  `DecidableRel` instance for its adjacency.

## Main results

* `SimpleGraph.join_adj_inl_inl`, `SimpleGraph.join_adj_inr_inr`, `SimpleGraph.join_adj_inl_inr`,
  `SimpleGraph.join_adj_inr_inl`: adjacency in the join.
* `SimpleGraph.compl_join`: `(join G H)ᶜ = Gᶜ ⊕g Hᶜ`.
* `SimpleGraph.isIndepSet_join_image_inl`, `SimpleGraph.isIndepSet_join_image_inr`: a set of
  vertices of one side is independent in the join exactly when it is independent in that graph.
* `SimpleGraph.IsIndepSet.toLeft_of_join`, `SimpleGraph.IsIndepSet.toRight_of_join`: the two sides
  of an independent set of the join are independent.
* `SimpleGraph.compl_completeBipartiteGraph`: the complement of `completeBipartiteGraph V W` is
  the disjoint union of the complete graphs on `V` and `W`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press, 2010, §7.1, p. 188.

The definition is adapted from B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
file `ASGT/GraphSpectra/Families.lean` (`join`).
-/

public section

namespace SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- The join of `G` and `H`: the disjoint union `G ⊕g H` with every vertex of `G` adjacent to
every vertex of `H`. -/
def join : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ completeBipartiteGraph V W

/-- The defining formula of `SimpleGraph.join`. -/
theorem join_def : join G H = (G ⊕g H) ⊔ completeBipartiteGraph V W := (rfl)

variable {G H}

/-- Two vertices of `G` are adjacent in the join exactly when they are adjacent in `G`. -/
@[simp]
theorem join_adj_inl_inl {v v' : V} : (join G H).Adj (.inl v) (.inl v') ↔ G.Adj v v' := by
  simp [join_def]

/-- Two vertices of `H` are adjacent in the join exactly when they are adjacent in `H`. -/
@[simp]
theorem join_adj_inr_inr {w w' : W} : (join G H).Adj (.inr w) (.inr w') ↔ H.Adj w w' := by
  simp [join_def]

/-- Every vertex of `G` is adjacent in the join to every vertex of `H`. -/
@[simp]
theorem join_adj_inl_inr {v : V} {w : W} : (join G H).Adj (.inl v) (.inr w) := by
  simp [join_def]

/-- Every vertex of `H` is adjacent in the join to every vertex of `G`. -/
@[simp]
theorem join_adj_inr_inl {w : W} {v : V} : (join G H).Adj (.inr w) (.inl v) := by
  simp [join_def]

variable (G H) in
/-- Adjacency in the join of graphs with decidable adjacency is decidable, as adjacency in the
supremum of a disjoint union and a complete bipartite graph. -/
instance [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (join G H).Adj :=
  inferInstanceAs (DecidableRel ((G ⊕g H) ⊔ completeBipartiteGraph V W).Adj)

variable (G H)

/-- The complement of the join is the disjoint union of the complements. -/
theorem compl_join : (join G H)ᶜ = Gᶜ ⊕g Hᶜ := by
  ext (v | w) (v' | w') <;> simp [compl_adj]

variable (V W) in
/-- The complement of the complete bipartite graph is the disjoint union of the complete graphs
on its two sides. -/
theorem compl_completeBipartiteGraph :
    (completeBipartiteGraph V W)ᶜ = (⊤ : SimpleGraph V) ⊕g (⊤ : SimpleGraph W) := by
  simpa [join_def] using compl_join (⊥ : SimpleGraph V) (⊥ : SimpleGraph W)

/-! ### Independent sets -/

variable {G H}

/-- A set of vertices of `G` is independent in the join exactly when it is independent in `G`. -/
@[simp]
theorem isIndepSet_join_image_inl {s : Set V} :
    (join G H).IsIndepSet (Sum.inl '' s) ↔ G.IsIndepSet s :=
  Sum.inl_injective.injOn.pairwise_image.trans
    ⟨fun h ↦ h.mono' fun _ _ ↦ mt join_adj_inl_inl.2,
      fun h ↦ h.mono' fun _ _ ↦ mt join_adj_inl_inl.1⟩

/-- A set of vertices of `H` is independent in the join exactly when it is independent in `H`. -/
@[simp]
theorem isIndepSet_join_image_inr {t : Set W} :
    (join G H).IsIndepSet (Sum.inr '' t) ↔ H.IsIndepSet t :=
  Sum.inr_injective.injOn.pairwise_image.trans
    ⟨fun h ↦ h.mono' fun _ _ ↦ mt join_adj_inr_inr.2,
      fun h ↦ h.mono' fun _ _ ↦ mt join_adj_inr_inr.1⟩

/-- The vertices of `G` in an independent set of the join form an independent set of `G`. -/
theorem IsIndepSet.toLeft_of_join {s : Finset (V ⊕ W)}
    (hs : (join G H).IsIndepSet (s : Set (V ⊕ W))) : G.IsIndepSet (s.toLeft : Set V) :=
  isIndepSet_join_image_inl.1 <| hs.mono <| Set.image_subset_iff.2 fun _ ↦ Finset.mem_toLeft.1

/-- The vertices of `H` in an independent set of the join form an independent set of `H`. -/
theorem IsIndepSet.toRight_of_join {s : Finset (V ⊕ W)}
    (hs : (join G H).IsIndepSet (s : Set (V ⊕ W))) : H.IsIndepSet (s.toRight : Set W) :=
  isIndepSet_join_image_inr.1 <| hs.mono <| Set.image_subset_iff.2 fun _ ↦ Finset.mem_toRight.1

end SimpleGraph
