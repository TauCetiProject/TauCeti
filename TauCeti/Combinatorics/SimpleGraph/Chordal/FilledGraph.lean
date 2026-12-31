/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import TauCeti.Combinatorics.SimpleGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Order
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.SetSeparator

/-!
# Elimination graphs and the filled graph

Symmetric Gaussian elimination on a sparse matrix is modelled by elimination on its graph.
Eliminating a vertex `v` of a simple graph `G` (`SimpleGraph.eliminateVertex G v`) makes the
neighbours of `v` pairwise adjacent and isolates `v`; the vertex type is kept. On the vertices
`Fin n`, the elimination graphs `SimpleGraph.eliminationGraph G k` eliminate the vertices
`0, …, k - 1` in turn, and the filled graph `SimpleGraph.filledGraph G` is the union of all
elimination graphs: its edges are those of `G` together with the fill created by the
elimination.

The fill-path theorem of Rose, Tarjan and Lueker describes the filled graph without reference
to the elimination: two distinct vertices are adjacent in it exactly when they are joined by a
walk in `G` whose other vertices are smaller than both. The proof rests on two facts about a
single elimination: a walk in the eliminated graph expands to a walk in the original graph
using only vertices of the given walk and possibly the eliminated vertex, and a walk in the
original graph between surviving vertices shortcuts to a walk in the eliminated graph avoiding
the eliminated vertex.

Parter's rule follows: the natural order of `Fin n` is a perfect elimination ordering of the
filled graph, so the filled graph is chordal by the theorem of Fulkerson and Gross. The filled
graph is the least supergraph of `G` for which the natural order is a perfect elimination ordering.

## Main definitions

* `SimpleGraph.eliminateVertex G v`: the elimination of the vertex `v` from `G`.
* `SimpleGraph.eliminationGraph G k`: the graph obtained from `G` on `Fin n` by eliminating the
  vertices `0, …, k - 1` in turn.
* `SimpleGraph.filledGraph G`: the union of the elimination graphs.

## Main results

* `SimpleGraph.Walk.exists_walk_of_eliminateVertex`,
  `SimpleGraph.Walk.exists_eliminateVertex_walk`: walks before and after one elimination.
* `SimpleGraph.eliminationGraph_adj_iff`: two vertices that are not yet eliminated after `k`
  steps are adjacent exactly when they are distinct and joined by a walk in `G` whose other
  vertices are among the eliminated ones.
* `SimpleGraph.eliminationGraph_le_filledGraph`: every elimination graph is contained in the
  filled graph.
* `SimpleGraph.filledGraph_adj_iff`: **the fill-path theorem**.
* `SimpleGraph.filledGraph_mono`: the filled graph is monotone in the graph.
* `SimpleGraph.not_filledGraph_adj_of_isVertexSetSeparator`: two vertices separated by a set of
  vertices larger than one of them are not adjacent in the filled graph.
* `SimpleGraph.val_le_add_of_filledGraph_adj`: the filled graph of a graph whose edges join
  vertices at most `p` apart has the same property.
* `SimpleGraph.filledGraph_adj_iff_eliminationGraph_adj`: for `j ≤ i`, `{i, j}` is an edge of
  the filled graph if and only if it is an edge of the `j`-th elimination graph.
* `SimpleGraph.isPerfectEliminationOrder_filledGraph`: **Parter's rule**, the natural order is
  a perfect elimination ordering of the filled graph;
  `SimpleGraph.filledGraph_adj_of_adj_of_adj` states it in terms of adjacency.
* `SimpleGraph.filledGraph_le_of_isPerfectEliminationOrder`: the filled graph is the least
  supergraph of `G` for which the natural order is a perfect elimination ordering.
* `SimpleGraph.isChordal_filledGraph`: the filled graph is chordal.
* `SimpleGraph.filledGraph_map_of_forall_lt`: if an injective relabelling `σ` increases along every
  edge of the filled graph, then the filled graph of the relabelled graph is the relabelled filled
  graph.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Section 4.12, pp. 274–277.
* T. A. Davis, S. Rajamanickam and W. M. Sid-Lakhdar, *A survey of direct methods for sparse
  linear systems*, Acta Numerica 25 (2016), 383–566, Section 4, pp. 395–397.
* D. J. Rose, R. E. Tarjan and G. S. Lueker, *Algorithmic aspects of vertex elimination on
  graphs*, SIAM J. Comput. 5 (1976).

The elimination of a vertex and the walk lemmas for one elimination are adapted from
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
`NASC/DirectMethods/SparseElimination.lean`.
-/

public section

namespace SimpleGraph

section Eliminate

variable {V : Type*} {G : SimpleGraph V} {v i j : V}

/-- The **elimination** of a vertex `v` from `G`: the neighbours of `v` become pairwise adjacent
and `v` becomes isolated, so the vertex type is kept. -/
def eliminateVertex (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ (G.Adj i j ∨ G.Adj i v ∧ G.Adj v j)
  symm := by
    constructor
    intro i j h
    obtain ⟨hij, hiv, hjv, h⟩ := h
    exact ⟨hij.symm, hjv, hiv, h.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- After eliminating `v`, two distinct vertices other than `v` are adjacent when they were
adjacent or both were adjacent to `v`. -/
@[simp]
theorem eliminateVertex_adj :
    (G.eliminateVertex v).Adj i j ↔
      i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ (G.Adj i j ∨ G.Adj i v ∧ G.Adj v j) :=
  Iff.rfl

/-- A walk after the elimination of `v` expands to a walk before it, using only vertices of the
given walk and possibly `v`. -/
theorem Walk.exists_walk_of_eliminateVertex (w : (G.eliminateVertex v).Walk i j) :
    ∃ u : G.Walk i j, ∀ a ∈ u.support, a = v ∨ a ∈ w.support := by
  induction w with
  | nil => exact ⟨.nil, fun _ h ↦ Or.inr h⟩
  | @cons i k j h w ih =>
    obtain ⟨u, hu⟩ := ih
    rcases h.2.2.2 with hG | ⟨hiv, hvk⟩
    · refine ⟨u.cons hG, fun a ha ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at ha ⊢
      grind
    · refine ⟨(u.cons hvk).cons hiv, fun a ha ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at ha ⊢
      grind

/-- A walk in the eliminated graph from a vertex other than `v` does not visit `v`. -/
theorem Walk.notMem_support_of_eliminateVertex (w : (G.eliminateVertex v).Walk i j)
    (hi : i ≠ v) : v ∉ w.support := by
  induction w with
  | nil => simpa using hi.symm
  | cons h w ih =>
    simpa [Walk.support_cons, hi.symm] using ih h.2.2.1

/-- The shortcut of a walk ending at a vertex other than `v`, started at `c`, which is either the
start of the walk or a neighbour of its start `v`. -/
private theorem Walk.exists_eliminateVertex_walk_aux {a b : V} (w : G.Walk a b) (hb : b ≠ v)
    {c : V} (hc : c ≠ v) (hca : c = a ∨ a = v ∧ G.Adj c a) :
    ∃ u : (G.eliminateVertex v).Walk c b, u.support ⊆ c :: w.support := by
  induction w generalizing c with
  | nil =>
    rcases hca with rfl | ⟨rfl, -⟩
    · exact ⟨.nil, by simp⟩
    · exact (hb rfl).elim
  | @cons a k b h w ih =>
    have hk := w.start_mem_support
    rcases hca with rfl | ⟨rfl, hcv⟩
    · by_cases hkv : k = v
      · subst hkv
        obtain ⟨u, hu⟩ := ih hb hc (Or.inr ⟨rfl, h⟩)
        exact ⟨u, fun x hx ↦ by grind [Walk.support_cons]⟩
      · obtain ⟨u, hu⟩ := ih hb hkv (Or.inl rfl)
        exact ⟨u.cons ⟨h.ne, hc, hkv, Or.inl h⟩, fun x hx ↦ by grind [Walk.support_cons]⟩
    · obtain ⟨u, hu⟩ := ih hb h.ne.symm (Or.inl rfl)
      by_cases hck : c = k
      · subst hck
        exact ⟨u, fun x hx ↦ by grind [Walk.support_cons]⟩
      · exact ⟨u.cons ⟨hck, hc, h.ne.symm, Or.inr ⟨hcv, h⟩⟩,
          fun x hx ↦ by grind [Walk.support_cons]⟩

/-- A walk between vertices other than `v` shortcuts to a walk in the graph with `v` eliminated,
whose vertices are among those of the given walk. -/
theorem Walk.exists_eliminateVertex_walk (w : G.Walk i j) (hi : i ≠ v) (hj : j ≠ v) :
    ∃ u : (G.eliminateVertex v).Walk i j, u.support ⊆ w.support := by
  obtain ⟨u, hu⟩ := w.exists_eliminateVertex_walk_aux hj hi (Or.inl rfl)
  exact ⟨u, fun x hx ↦ by grind [Walk.start_mem_support]⟩

end Eliminate

section Filled

variable {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} {i j : Fin n}

/-- The **elimination graphs** of a graph on `Fin n`: `G₀ = G`, and `G_{k+1}` is `G_k` with the
vertex `k` eliminated (and `G_{k+1} = G_k` once `n ≤ k`). -/
def eliminationGraph (G : SimpleGraph (Fin n)) : ℕ → SimpleGraph (Fin n)
  | 0 => G
  | k + 1 => if hk : k < n then eliminateVertex (eliminationGraph G k) ⟨k, hk⟩
      else eliminationGraph G k

/-- No vertex is eliminated in the zeroth elimination graph. -/
@[simp]
theorem eliminationGraph_zero (G : SimpleGraph (Fin n)) : G.eliminationGraph 0 = G :=
  (rfl)

/-- The `k + 1`-st elimination graph eliminates the vertex `k` from the `k`-th. -/
theorem eliminationGraph_succ_of_lt (G : SimpleGraph (Fin n)) (hk : k < n) :
    G.eliminationGraph (k + 1) = (G.eliminationGraph k).eliminateVertex ⟨k, hk⟩ := by
  simp [eliminationGraph, hk]

/-- Once all vertices are eliminated, the elimination graphs are constant. -/
theorem eliminationGraph_succ_of_le (G : SimpleGraph (Fin n)) (hk : n ≤ k) :
    G.eliminationGraph (k + 1) = G.eliminationGraph k := by
  simp [eliminationGraph, hk.not_gt]

/-- The vertices `0, …, k - 1` are isolated in the `k`-th elimination graph. -/
theorem le_of_eliminationGraph_adj (h : (G.eliminationGraph k).Adj i j) : k ≤ i := by
  induction k generalizing i j with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases hk : k < n
    · rw [eliminationGraph_succ_of_lt G hk, eliminateVertex_adj] at h
      obtain ⟨-, hi, -, h⟩ := h
      have := h.elim ih fun h ↦ ih h.1
      have : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
      lia
    · rw [eliminationGraph_succ_of_le G (not_lt.1 hk)] at h
      have := ih h
      lia

/-- A walk in the `k`-th elimination graph expands to a walk in `G` using only vertices of the
given walk and possibly eliminated vertices. -/
theorem Walk.exists_walk_of_eliminationGraph (w : (G.eliminationGraph k).Walk i j) :
    ∃ u : G.Walk i j, ∀ a ∈ u.support, (a : ℕ) < k ∨ a ∈ w.support := by
  induction k generalizing i j with
  | zero => exact ⟨w, fun a ha ↦ Or.inr ha⟩
  | succ k ih =>
    by_cases hk : k < n
    · obtain ⟨u, hu⟩ :=
        (w.mapLe (eliminationGraph_succ_of_lt G hk).le).exists_walk_of_eliminateVertex
      obtain ⟨u', hu'⟩ := ih u
      refine ⟨u', fun a ha ↦ ?_⟩
      rcases hu' a ha with h | h
      · exact Or.inl (by lia)
      · rcases hu a h with rfl | h
        · exact Or.inl (by simp)
        · exact Or.inr (by simpa using h)
    · obtain ⟨u, hu⟩ := ih (w.mapLe (eliminationGraph_succ_of_le G (not_lt.1 hk)).le)
      refine ⟨u, fun a ha ↦ ?_⟩
      rcases hu a ha with h | h
      · exact Or.inl (by lia)
      · exact Or.inr (by simpa using h)

/-- A walk in `G` between vertices that are not eliminated after `k` steps shortcuts to a walk in
the `k`-th elimination graph through vertices of the given walk that are not eliminated. -/
theorem Walk.exists_eliminationGraph_walk (w : G.Walk i j) (hi : k ≤ i) (hj : k ≤ j) :
    ∃ u : (G.eliminationGraph k).Walk i j, ∀ a ∈ u.support, a ∈ w.support ∧ k ≤ a := by
  induction k generalizing i j with
  | zero => exact ⟨w, fun a ha ↦ ⟨ha, Nat.zero_le _⟩⟩
  | succ k ih =>
    by_cases hk : k < n
    · obtain ⟨u, hu⟩ := ih w (by lia) (by lia)
      have hne {a : Fin n} (ha : k + 1 ≤ a) : a ≠ ⟨k, hk⟩ := fun h ↦ by subst h; simp at ha
      obtain ⟨u', hu'⟩ := u.exists_eliminateVertex_walk (hne hi) (hne hj)
      have hv := u'.notMem_support_of_eliminateVertex (hne hi)
      refine ⟨u'.mapLe (eliminationGraph_succ_of_lt G hk).ge, fun a ha ↦ ?_⟩
      rw [Walk.support_mapLe_eq_support] at ha
      obtain ⟨haw, hka⟩ := hu a (hu' ha)
      have hav : a ≠ ⟨k, hk⟩ := fun h ↦ hv (h ▸ ha)
      have : (a : ℕ) ≠ k := fun h ↦ hav (Fin.ext h)
      exact ⟨haw, by lia⟩
    · have := i.isLt
      lia

/-- **Fill paths in an elimination graph.** Two vertices that are not eliminated after `k` steps
are adjacent in the `k`-th elimination graph exactly when they are distinct and joined by a walk
in `G` whose other vertices are eliminated. -/
theorem eliminationGraph_adj_iff (hi : k ≤ i) (hj : k ≤ j) :
    (G.eliminationGraph k).Adj i j ↔
      i ≠ j ∧ ∃ w : G.Walk i j, ∀ a ∈ w.support, a = i ∨ a = j ∨ (a : ℕ) < k := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h.toWalk.exists_walk_of_eliminationGraph
    refine ⟨h.ne, w, fun a ha ↦ ?_⟩
    have := hw a ha
    simp at this
    tauto
  · rintro ⟨hij, w, hw⟩
    obtain ⟨u, hu⟩ := w.exists_eliminationGraph_walk hi hj
    cases u with
    | nil => exact (hij rfl).elim
    | @cons _ m _ h u =>
      obtain ⟨hm, hkm⟩ := hu m (by simp)
      rcases hw m hm with rfl | rfl | hmk
      · exact (h.ne rfl).elim
      · exact h
      · lia

/-- The **filled graph** of a graph on `Fin n`: the union of its elimination graphs, that is, `G`
together with the fill created by eliminating the vertices in their natural order. -/
def filledGraph (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  ⨆ k : Fin (n + 1), G.eliminationGraph k

/-- The filled graph is the union of the elimination graphs. -/
theorem filledGraph_def (G : SimpleGraph (Fin n)) :
    G.filledGraph = ⨆ k : Fin (n + 1), G.eliminationGraph k :=
  (rfl)

/-- The filled graph contains the graph. -/
theorem le_filledGraph (G : SimpleGraph (Fin n)) : G ≤ G.filledGraph :=
  le_iSup_of_le (0 : Fin (n + 1)) le_rfl

/-- Every elimination graph is contained in the filled graph. -/
theorem eliminationGraph_le_filledGraph (G : SimpleGraph (Fin n)) (k : ℕ) :
    G.eliminationGraph k ≤ G.filledGraph := fun i j h ↦ by
  rw [filledGraph_def, iSup_adj]
  -- an edge of the `k`-th elimination graph forces `k ≤ i < n`
  exact ⟨⟨k, by have := le_of_eliminationGraph_adj h; omega⟩, h⟩

/-- **The fill-path theorem** of Rose, Tarjan and Lueker: `i` and `j` are adjacent in the filled
graph exactly when they are distinct and joined by a walk in `G` whose other vertices are all
smaller than both. -/
theorem filledGraph_adj_iff (G : SimpleGraph (Fin n)) (i j : Fin n) :
    G.filledGraph.Adj i j ↔
      i ≠ j ∧ ∃ w : G.Walk i j, ∀ v ∈ w.support, v = i ∨ v = j ∨ (v < i ∧ v < j) := by
  rw [filledGraph_def, iSup_adj]
  constructor
  · rintro ⟨k, h⟩
    have hi := le_of_eliminationGraph_adj h
    have hj := le_of_eliminationGraph_adj h.symm
    obtain ⟨hij, w, hw⟩ := (eliminationGraph_adj_iff hi hj).1 h
    refine ⟨hij, w, fun v hv ↦ ?_⟩
    rcases hw v hv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨Fin.lt_def.2 (by lia), Fin.lt_def.2 (by lia)⟩)
  · rintro ⟨hij, w, hw⟩
    refine ⟨⟨min i j, by lia⟩, (eliminationGraph_adj_iff (by simp) (by simp)).2
      ⟨hij, w, fun v hv ↦ ?_⟩⟩
    rcases hw v hv with h | h | ⟨h₁, h₂⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (lt_min (Fin.lt_def.1 h₁) (Fin.lt_def.1 h₂)))

/-- The filled graph is monotone: fill created in a graph is also created in every supergraph. -/
@[gcongr]
theorem filledGraph_mono {H : SimpleGraph (Fin n)} (h : G ≤ H) : G.filledGraph ≤ H.filledGraph :=
  fun i j hij ↦ by
    obtain ⟨hne, w, hw⟩ := (filledGraph_adj_iff G i j).1 hij
    exact (filledGraph_adj_iff H i j).2 ⟨hne, w.mapLe h, by simpa using hw⟩

/-- **Separation prevents fill.** If `S` separates `i` from `j` in `G`, avoids `i` and `j`, and
contains only vertices larger than `i` or `j`, then `i` and `j` are not adjacent in the filled
graph. -/
theorem not_filledGraph_adj_of_isVertexSetSeparator {S : Set (Fin n)}
    (hS : G.IsVertexSetSeparator S {i} {j}) (hi : i ∉ S) (hj : j ∉ S)
    (hlt : ∀ v ∈ S, i < v ∨ j < v) : ¬G.filledGraph.Adj i j := fun h ↦ by
  obtain ⟨-, w, hw⟩ := (filledGraph_adj_iff G i j).1 h
  obtain ⟨v, hv, hvS⟩ := hS.exists_mem_support rfl rfl w
  rcases hw v hv with rfl | rfl | ⟨hvi, hvj⟩
  · exact hi hvS
  · exact hj hvS
  · rcases hlt v hvS with h | h
    · exact lt_asymm hvi h
    · exact lt_asymm hvj h

/-- **The filled graph keeps the bandwidth.** If every edge of `G` joins vertices at most `p`
apart, so does every edge of its filled graph. -/
theorem val_le_add_of_filledGraph_adj {p : ℕ} (hG : ∀ k l, G.Adj k l → (k : ℕ) ≤ l + p)
    (h : G.filledGraph.Adj i j) : (i : ℕ) ≤ j + p := by
  obtain ⟨hij, w, hw⟩ := (filledGraph_adj_iff G i j).1 h
  cases w with
  | nil => exact (hij rfl).elim
  | @cons _ v _ hv w =>
    -- the first step goes from `i` to `j` or to a vertex below `j`
    have := hG i v hv
    rcases hw v (by simp) with rfl | rfl | ⟨-, hvj⟩
    · exact (hv.ne rfl).elim
    · exact this
    · exact this.trans (by have := Fin.lt_def.1 hvj; lia)

/-- **Parter's rule**: the natural order is a perfect elimination ordering of the filled graph;
two larger neighbours of a vertex in the filled graph are adjacent. -/
theorem isPerfectEliminationOrder_filledGraph (G : SimpleGraph (Fin n)) :
    G.filledGraph.IsPerfectEliminationOrder (Equiv.refl (Fin n)) := by
  rw [isPerfectEliminationOrder_iff]
  intro v x y hx hy hvx hvy hxy
  simp only [Equiv.refl_apply] at hvx hvy
  obtain ⟨-, w₁, hw₁⟩ := (filledGraph_adj_iff G v x).1 hx
  obtain ⟨-, w₂, hw₂⟩ := (filledGraph_adj_iff G v y).1 hy
  refine (filledGraph_adj_iff G x y).2 ⟨hxy, w₁.reverse.append w₂, fun a ha ↦ ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at ha
  rcases ha with ha | ha
  · have := hw₁ a ha
    grind
  · have := hw₂ a ha
    grind

/-- Parter's rule in terms of adjacency: two distinct larger neighbours of a vertex in the filled
graph are adjacent in the filled graph. -/
theorem filledGraph_adj_of_adj_of_adj {v x y : Fin n} (hx : G.filledGraph.Adj v x)
    (hy : G.filledGraph.Adj v y) (hvx : v < x) (hvy : v < y) (hxy : x ≠ y) :
    G.filledGraph.Adj x y :=
  (isPerfectEliminationOrder_filledGraph G).adj hx hy
    (by rwa [Equiv.refl_apply, Equiv.refl_apply]) (by rwa [Equiv.refl_apply, Equiv.refl_apply]) hxy

/-- **Minimality of the filled graph**: the filled graph is the least supergraph of `G` for which
the natural order is a perfect elimination ordering. -/
theorem filledGraph_le_of_isPerfectEliminationOrder {G H : SimpleGraph (Fin n)} (hGH : G ≤ H)
    (hH : H.IsPerfectEliminationOrder (Equiv.refl (Fin n))) : G.filledGraph ≤ H := by
  have key (k : ℕ) : G.eliminationGraph k ≤ H := by
    induction k with
    | zero => exact hGH
    | succ k ih =>
      by_cases hk : k < n
      · rw [eliminationGraph_succ_of_lt G hk]
        rintro i j ⟨hij, hi, hj, h | ⟨hiv, hvj⟩⟩
        · exact ih h
        · have h₁ := le_of_eliminationGraph_adj hiv
          have h₂ := le_of_eliminationGraph_adj hvj.symm
          have hi' : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          have hj' : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          exact hH.adj (ih hiv.symm) (ih hvj) (Fin.lt_def.2 (by simp only [Equiv.refl_apply]; lia))
            (Fin.lt_def.2 (by simp only [Equiv.refl_apply]; lia)) hij
      · rw [eliminationGraph_succ_of_le G (not_lt.1 hk)]
        exact ih
  exact iSup_le fun k ↦ key k

/-- For `j ≤ i`, `{i, j}` is an edge of the filled graph if and only if it is an edge of the
`j`-th elimination graph: a filled edge is created by the time `j` is eliminated. -/
theorem filledGraph_adj_iff_eliminationGraph_adj (hji : j ≤ i) :
    G.filledGraph.Adj i j ↔ (G.eliminationGraph j).Adj i j := by
  refine ⟨fun h ↦ ?_, fun h ↦ eliminationGraph_le_filledGraph G j h⟩
  obtain ⟨hij, w, hw⟩ := (filledGraph_adj_iff G i j).1 h
  refine (eliminationGraph_adj_iff (Fin.le_def.1 hji) le_rfl).2 ⟨hij, w, fun v hv ↦ ?_⟩
  rcases hw v hv with h | h | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Fin.lt_def.1 h))

/-- **The filled graph is chordal**, by Parter's rule and the theorem of Fulkerson and Gross. -/
theorem isChordal_filledGraph (G : SimpleGraph (Fin n)) : G.filledGraph.IsChordal :=
  (isPerfectEliminationOrder_filledGraph G).isChordal

/-- If an injective relabelling `σ` increases along every edge of the filled graph of `G`, from the
smaller endpoint to the larger, then the filled graph of the relabelled graph is the relabelled
filled graph. -/
theorem filledGraph_map_of_forall_lt {m : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n ↪ Fin m)
    (hσ : ∀ i k, i < k → G.filledGraph.Adj i k → σ i < σ k) :
    (G.map σ).filledGraph = G.filledGraph.map σ := by
  apply le_antisymm
  · -- The natural order is a perfect elimination ordering of the relabelled filled graph.
    refine filledGraph_le_of_isPerfectEliminationOrder (map_monotone σ G.le_filledGraph)
      (isPerfectEliminationOrder_iff.2 fun v x y hx hy hvx hvy hxy ↦ ?_)
    rw [map_adj] at hx hy
    obtain ⟨v, x, hx, rfl, rfl⟩ := hx
    obtain ⟨v', y, hy, hv, rfl⟩ := hy
    obtain rfl := σ.injective hv
    exact map_adj_apply.2 (filledGraph_adj_of_adj_of_adj hx hy
      ((lt_iff_lt_of_adj hσ hx).1 hvx) ((lt_iff_lt_of_adj hσ hy).1 hvy)
      (ne_of_apply_ne σ hxy))
  · -- The natural order is a perfect elimination ordering of the common part of the filled graph
    -- and of the pullback of the new filled graph: on its edges `σ` keeps the order.
    rw [map_le_iff_le_comap]
    refine (filledGraph_le_of_isPerfectEliminationOrder
      (H := G.filledGraph ⊓ (G.map σ).filledGraph.comap σ)
      (le_inf G.le_filledGraph (map_le_iff_le_comap.1 (le_filledGraph _)))
      (isPerfectEliminationOrder_iff.2 fun v x y hx hy hvx hvy hxy ↦ ?_)).trans inf_le_right
    rw [inf_adj, comap_adj] at hx hy ⊢
    exact ⟨filledGraph_adj_of_adj_of_adj hx.1 hy.1 hvx hvy hxy,
      filledGraph_adj_of_adj_of_adj hx.2 hy.2 (hσ v x hvx hx.1) (hσ v y hvy hy.1)
        (σ.injective.ne hxy)⟩

end Filled

end SimpleGraph
