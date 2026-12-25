/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Attaching a pendant path to a graph

For a simple graph `G` on `V`, a vertex `w` and `k : ℕ`, the graph `G.attachPath w k` on
`V ⊕ Fin k` is `G` together with a pendant path of `k` new vertices hanging from `w`: the new
vertices `0, 1, …, k - 1` form a path, in the order of `Fin k`, and the vertex `0` is joined to
`w`. The pendant path thus has `k` edges, and for `k ≥ 1` its far end `k - 1` is a vertex of
degree `1`.

Attaching two pendant paths at the same vertex, `(G.attachPath w k).attachPath (.inl w) l`, gives
the graph `G(k, l)` of the grafting operation, which moves vertices from one pendant path to the
other and compares the largest adjacency eigenvalues of the results.

## Main definitions

* `SimpleGraph.attachPath G w k`: `G` with a pendant path of `k` vertices attached at `w`.
* `SimpleGraph.Embedding.attachPathInl`, `SimpleGraph.Embedding.attachPathInr`: the embeddings of
  `G` and of the path `pathGraph k` into `G.attachPath w k`.
* `SimpleGraph.Embedding.attachPathCastLE`: for `j ≤ k`, the embedding of `G.attachPath w j` into
  `G.attachPath w k` as the initial segment of the pendant path.

## Main results

* `SimpleGraph.Embedding.range_attachPathCastLE`: the range of `attachPathCastLE` is `G` together
  with the first `j` vertices of the pendant path.
* `SimpleGraph.degree_attachPath_inr_last`: the far end of a nonempty pendant path has degree
  `1`.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (w : V)

/-- The graph `G` with a pendant path of `k` new vertices attached at the vertex `w`: the new
vertices, indexed by `Fin k`, form the path `pathGraph k`, and the vertex `0` is joined to `w`. -/
def attachPath (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr i => a = w ∧ (i : ℕ) = 0
    | .inr i, .inl a => a = w ∧ (i : ℕ) = 0
    | .inr i, .inr j => (pathGraph k).Adj i j
  symm := ⟨by
    rintro (a | i) (b | j) h
    exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (a | i) h
    exacts [G.loopless.irrefl a h, (pathGraph k).loopless.irrefl i h]⟩

variable {G w} {k : ℕ}

@[simp]
theorem attachPath_adj_inl_inl {a b : V} :
    (G.attachPath w k).Adj (.inl a) (.inl b) ↔ G.Adj a b :=
  Iff.rfl

@[simp]
theorem attachPath_adj_inl_inr {a : V} {i : Fin k} :
    (G.attachPath w k).Adj (.inl a) (.inr i) ↔ a = w ∧ (i : ℕ) = 0 :=
  Iff.rfl

@[simp]
theorem attachPath_adj_inr_inl {a : V} {i : Fin k} :
    (G.attachPath w k).Adj (.inr i) (.inl a) ↔ a = w ∧ (i : ℕ) = 0 :=
  Iff.rfl

@[simp]
theorem attachPath_adj_inr_inr {i j : Fin k} :
    (G.attachPath w k).Adj (.inr i) (.inr j) ↔ (pathGraph k).Adj i j :=
  Iff.rfl

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (G.attachPath w k).Adj
  | .inl _, .inl _ => decidable_of_iff _ attachPath_adj_inl_inl.symm
  | .inl _, .inr _ => decidable_of_iff _ attachPath_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ attachPath_adj_inr_inl.symm
  | .inr _, .inr _ => decidable_of_iff _ attachPath_adj_inr_inr.symm

variable (G w k)

/-- The embedding of `G` into `G.attachPath w k`. -/
def Embedding.attachPathInl : G ↪g G.attachPath w k where
  toFun := .inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- The embedding of the path `pathGraph k` into `G.attachPath w k` as the pendant path. -/
def Embedding.attachPathInr : pathGraph k ↪g G.attachPath w k where
  toFun := .inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

/-- For `j ≤ k`, the embedding of `G.attachPath w j` into `G.attachPath w k` that fixes `G` and
maps the pendant path of `j` vertices onto the first `j` vertices of the pendant path of `k`
vertices. -/
def Embedding.attachPathCastLE {j : ℕ} (h : j ≤ k) : G.attachPath w j ↪g G.attachPath w k where
  toFun := Sum.map id (Fin.castLE h)
  inj' := Sum.map_injective.2 ⟨Function.injective_id, Fin.castLE_injective h⟩
  map_rel_iff' := by
    rintro (a | i) (b | i') <;> simp [pathGraph_adj]

variable {G w k}

@[simp]
theorem Embedding.coe_attachPathInl : ⇑(Embedding.attachPathInl G w k) = Sum.inl :=
  (rfl)

@[simp]
theorem Embedding.coe_attachPathInr : ⇑(Embedding.attachPathInr G w k) = Sum.inr :=
  (rfl)

@[simp]
theorem Embedding.coe_attachPathCastLE {j : ℕ} (h : j ≤ k) :
    ⇑(Embedding.attachPathCastLE G w k h) = Sum.map id (Fin.castLE h) :=
  (rfl)

/-- The range of `Embedding.attachPathCastLE` consists of the vertices of `G` and the first `j`
vertices of the pendant path. -/
theorem Embedding.range_attachPathCastLE {j : ℕ} (h : j ≤ k) :
    Set.range (Embedding.attachPathCastLE G w k h) =
      Set.range Sum.inl ∪ Sum.inr '' {i : Fin k | (i : ℕ) < j} := by
  ext (a | i)
  · simp
  · simp [Fin.ext_iff, Fin.exists_iff]

/-- The far end of a nonempty pendant path is a vertex of degree `1`: its only neighbour is the
previous vertex of the path, or `w` if the path has a single vertex. -/
theorem degree_attachPath_inr_last [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (G.attachPath w (k + 1)).degree (.inr (Fin.last k)) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  rcases k with _ | k
  · refine ⟨.inl w, by simp, ?_⟩
    rintro (a | i) h
    · simp_all
    · simp [pathGraph_adj] at h
  · refine ⟨.inr ⟨k, by omega⟩, by simp [pathGraph_adj], ?_⟩
    rintro (a | i) h
    · simp at h
    · simp only [attachPath_adj_inr_inr, pathGraph_adj, Fin.val_last] at h
      simp only [Sum.inr.injEq, Fin.ext_iff]
      omega

end SimpleGraph
