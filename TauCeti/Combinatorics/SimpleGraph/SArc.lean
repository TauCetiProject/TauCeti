/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Combinatorics.SimpleGraph.Backtracking
public import TauCeti.Combinatorics.SimpleGraph.Transitive
import Mathlib.Data.Fin.VecNotation
import TauCeti.Combinatorics.SimpleGraph.WalkFrom

/-!
# `s`-arcs and `s`-arc-transitive graphs

An `s`-arc of a simple graph is a sequence `v₀, …, v_s` of vertices in which consecutive vertices
are adjacent and no vertex equals the vertex two places further along, `v_{i-1} ≠ v_{i+1}`: the
vertex sequence of a walk of length `s` that does not backtrack. The automorphism group `G ≃g G`
acts on the `s`-arcs, and a graph is `s`-arc-transitive when this action is transitive. For
`s = 0` and `s = 1` this is vertex- and arc-transitivity. If every vertex has at least two
neighbours, every `s`-arc extends to an `(s + 1)`-arc, so `(s + 1)`-arc-transitivity implies
`s`-arc-transitivity. Without that condition it fails: the star `K_{1,3}` is `2`-arc-transitive
but not arc-transitive.

## Main definitions

* `SimpleGraph.IsSArc`: a vertex sequence `Fin (s + 1) → V` is an `s`-arc.
* `SimpleGraph.sArcs`: the `s`-arcs, as a set of vertex sequences stable under the automorphism
  group, which therefore acts on them.
* `SimpleGraph.IsSArcTransitive`: `G ≃g G` acts transitively on the `s`-arcs.

## Main results

* `SimpleGraph.isSArc_iff`, `SimpleGraph.isSArcTransitive_iff`: the two notions unfolded.
* `SimpleGraph.isSArc_zero`, `SimpleGraph.isSArc_one_iff`: every vertex is a `0`-arc, and a
  `1`-arc is a pair of adjacent vertices.
* `SimpleGraph.isSArc_snoc_iff`: when a vertex sequence extended by one vertex is an arc.
* `SimpleGraph.IsSArc.exists_isSArc_snoc`: an `s`-arc whose last vertex has at least two
  neighbours extends to an `(s + 1)`-arc.
* `SimpleGraph.Embedding.isSArc_comp_iff`, `SimpleGraph.Iso.isSArc_comp_iff`: graph embeddings
  and isomorphisms preserve and reflect `s`-arcs; in particular `G.sArcs s` is stable under
  automorphisms.
* `SimpleGraph.Iso.isSArcTransitive_iff`: `s`-arc-transitivity is invariant under graph
  isomorphism.
* `SimpleGraph.Walk.isSArc_getVert_iff`: the vertex sequence of a walk is an arc exactly when no
  two consecutive edges of the walk coincide.
* `SimpleGraph.isSArc_iff_exists_walk`: the `s`-arcs are exactly the vertex sequences of the walks
  of length `s` without two coinciding consecutive edges.
* `SimpleGraph.isSArcTransitive_zero_iff`, `SimpleGraph.isSArcTransitive_one_iff` and their
  conjunction `SimpleGraph.isSArcTransitive_zero_iff_and_one_iff`: `0`-arc-transitivity is
  vertex-transitivity and `1`-arc-transitivity is arc-transitivity.
* `SimpleGraph.IsSArcTransitive.of_succ_of_nontrivial`: if every vertex has at least two
  neighbours, `(s + 1)`-arc-transitivity implies `s`-arc-transitivity.
* `SimpleGraph.IsSArcTransitive.of_succ`: the same for a locally finite graph in which every
  vertex has degree at least `2`.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §4.1.

Adapted from B. Braams, `lean-ASGT`, file `ASGT/GraphSymmetryAndCayleyGraphs/Connectivity.lean`
(`IsSArc`, `IsSArcTransitive`, `isSArcTransitive_zero_iff_and_one_iff`,
`IsSArcTransitive.of_succ`), <https://github.com/bjbraams/lean-ASGT>.
-/

public section

namespace SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) {G' : SimpleGraph W}

/-- An `s`-arc of `G` is a sequence `v₀, …, v_s` of vertices in which consecutive vertices are
adjacent and each vertex differs from the vertex two places further along,
`v_{i-1} ≠ v_{i+1}`. -/
def IsSArc (s : ℕ) (a : Fin (s + 1) → V) : Prop :=
  (∀ i : Fin s, G.Adj (a i.castSucc) (a i.succ)) ∧
    ∀ i j : Fin (s + 1), (j : ℕ) = i + 2 → a i ≠ a j

variable {G} {s : ℕ} {a : Fin (s + 1) → V}

/-- Unfolding `SimpleGraph.IsSArc`: consecutive vertices are adjacent, and vertices two places
apart are different. -/
theorem isSArc_iff : G.IsSArc s a ↔ (∀ i : Fin s, G.Adj (a i.castSucc) (a i.succ)) ∧
    ∀ i j : Fin (s + 1), (j : ℕ) = i + 2 → a i ≠ a j :=
  Iff.rfl

/-- Consecutive vertices of an `s`-arc are adjacent. -/
theorem IsSArc.adj (ha : G.IsSArc s a) (i : Fin s) : G.Adj (a i.castSucc) (a i.succ) :=
  ha.1 i

/-- Vertices two places apart in an `s`-arc are different. -/
theorem IsSArc.ne (ha : G.IsSArc s a) {i j : Fin (s + 1)} (hij : (j : ℕ) = i + 2) : a i ≠ a j :=
  ha.2 i j hij

/-- Every single vertex is a `0`-arc. -/
@[simp]
theorem isSArc_zero (a : Fin 1 → V) : G.IsSArc 0 a :=
  ⟨fun i => i.elim0, fun _ j hij => absurd j.isLt (by omega)⟩

/-- A `1`-arc is a pair of adjacent vertices. -/
@[simp]
theorem isSArc_one_iff (a : Fin 2 → V) : G.IsSArc 1 a ↔ G.Adj (a 0) (a 1) :=
  ⟨fun h => h.adj 0, fun h => ⟨fun i => by rwa [Fin.fin_one_eq_zero i],
    fun _ j hij => absurd j.isLt (by omega)⟩⟩

/-- A vertex sequence extended by one vertex `v` is an arc exactly when the sequence is an arc,
`v` is adjacent to its last vertex, and `v` differs from the vertex before the last one. -/
theorem isSArc_snoc_iff {v : V} : G.IsSArc (s + 1) (Fin.snoc a v) ↔
    G.IsSArc s a ∧ G.Adj (a (Fin.last s)) v ∧ ∀ i : Fin (s + 1), (i : ℕ) + 1 = s → a i ≠ v := by
  -- The adjacency conditions are those of the walk `Fin.snoc a v` from `a 0`.
  have hw := isWalkFrom_snoc (G := G) (v₀ := a 0) a v
  have h0 : (Fin.snoc a v : Fin (s + 2) → V) 0 = a 0 := by simp
  constructor
  · intro h
    have hw' := hw.1 ((isWalkFrom_iff _).2 ⟨h0, h.1⟩)
    refine ⟨⟨((isWalkFrom_iff a).1 hw'.1).2, fun i j hij => ?_⟩, hw'.2, fun i hi => ?_⟩
    · simpa using h.ne (i := i.castSucc) (j := j.castSucc) (by simpa using hij)
    · simpa using h.ne (i := i.castSucc) (j := Fin.last (s + 1)) (by simp; omega)
  · rintro ⟨ha, hadj, hne⟩
    refine ⟨((isWalkFrom_iff _).1 (hw.2 ⟨(isWalkFrom_iff a).2 ⟨rfl, ha.1⟩, hadj⟩)).2,
      fun i j hij => ?_⟩
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_of_val_ne (i := i) (j := Fin.last _)
      (by have := j.isLt; simp only [Fin.val_last]; omega))
    induction j using Fin.lastCases with
    | last => simpa using hne i (by simp only [Fin.val_last, Fin.val_castSucc] at hij; omega)
    | cast j => simpa using ha.ne (by simpa using hij)

/-- A graph embedding maps a vertex sequence to an `s`-arc exactly when the sequence is an
`s`-arc. -/
@[simp]
theorem Embedding.isSArc_comp_iff (f : G ↪g G') : G'.IsSArc s (f ∘ a) ↔ G.IsSArc s a := by
  simp [isSArc_iff, f.injective.ne_iff]

/-- A graph isomorphism maps a vertex sequence to an `s`-arc exactly when the sequence is an
`s`-arc. -/
@[simp]
theorem Iso.isSArc_comp_iff (f : G ≃g G') : G'.IsSArc s (f ∘ a) ↔ G.IsSArc s a :=
  f.toEmbedding.isSArc_comp_iff

variable (G) in
/-- The `s`-arcs of `G`, as a set of vertex sequences stable under the automorphisms of `G`. The
automorphism group acts on it by `(φ • a) i = φ (a i)`. -/
def sArcs (s : ℕ) : SubMulAction (G ≃g G) (Fin (s + 1) → V) where
  carrier := {a | G.IsSArc s a}
  smul_mem' φ _ ha := (Iso.isSArc_comp_iff φ).2 ha

/-- A vertex sequence lies in `G.sArcs s` exactly when it is an `s`-arc. -/
@[simp]
theorem mem_sArcs : a ∈ G.sArcs s ↔ G.IsSArc s a :=
  Iff.rfl

variable (G) in
/-- A graph is `s`-arc-transitive when its automorphism group acts transitively on its
`s`-arcs. -/
def IsSArcTransitive (s : ℕ) : Prop :=
  MulAction.IsPretransitive (G ≃g G) (G.sArcs s)

/-- Unfolding `SimpleGraph.IsSArcTransitive`: the automorphism group acts transitively on the
`s`-arcs. -/
theorem isSArcTransitive_iff_isPretransitive :
    G.IsSArcTransitive s ↔ MulAction.IsPretransitive (G ≃g G) (G.sArcs s) :=
  Iff.rfl

/-- A graph is `s`-arc-transitive exactly when every `s`-arc is carried to every other by an
automorphism. -/
theorem isSArcTransitive_iff : G.IsSArcTransitive s ↔
    ∀ a b : Fin (s + 1) → V, G.IsSArc s a → G.IsSArc s b → ∃ φ : G ≃g G, ⇑φ ∘ a = b := by
  rw [isSArcTransitive_iff_isPretransitive, MulAction.isPretransitive_iff]
  refine ⟨fun h a b ha hb => ?_, fun h x y => ?_⟩
  · obtain ⟨φ, hφ⟩ := h ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨φ, by simpa [Subtype.ext_iff, funext_iff] using hφ⟩
  · obtain ⟨φ, hφ⟩ := h x y x.property y.property
    exact ⟨φ, by simpa [Subtype.ext_iff, funext_iff] using hφ⟩

/-- `0`-arc-transitivity is vertex-transitivity. -/
theorem isSArcTransitive_zero_iff : G.IsSArcTransitive 0 ↔ G.IsVertexTransitive := by
  rw [isSArcTransitive_iff, isVertexTransitive_iff]
  refine ⟨fun h x y => ?_, fun h a b _ _ => ?_⟩
  · obtain ⟨φ, hφ⟩ := h (fun _ => x) (fun _ => y) (isSArc_zero _) (isSArc_zero _)
    exact ⟨φ, congrFun hφ 0⟩
  · obtain ⟨φ, hφ⟩ := h (a 0) (b 0)
    exact ⟨φ, funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hφ⟩

/-- `1`-arc-transitivity is arc-transitivity. -/
theorem isSArcTransitive_one_iff : G.IsSArcTransitive 1 ↔ G.IsArcTransitive := by
  rw [isSArcTransitive_iff, isArcTransitive_iff]
  refine ⟨fun h x y x' y' hxy hxy' => ?_, fun h a b ha hb => ?_⟩
  · obtain ⟨φ, hφ⟩ := h ![x, y] ![x', y'] (by simpa) (by simpa)
    exact ⟨φ, congrFun hφ 0, congrFun hφ 1⟩
  · obtain ⟨φ, h₀, h₁⟩ := h ((isSArc_one_iff a).1 ha) ((isSArc_one_iff b).1 hb)
    exact ⟨φ, funext fun i => by fin_cases i; exacts [h₀, h₁]⟩

/-- **Godsil–Royle, §4.1.** `0`-arc-transitivity is vertex-transitivity, and `1`-arc-transitivity
is arc-transitivity. -/
theorem isSArcTransitive_zero_iff_and_one_iff :
    (G.IsSArcTransitive 0 ↔ G.IsVertexTransitive) ∧
      (G.IsSArcTransitive 1 ↔ G.IsArcTransitive) :=
  ⟨isSArcTransitive_zero_iff, isSArcTransitive_one_iff⟩

private theorem IsSArcTransitive.of_iso (e : G ≃g G') (h : G.IsSArcTransitive s) :
    G'.IsSArcTransitive s := by
  rw [isSArcTransitive_iff] at h ⊢
  intro a b ha hb
  obtain ⟨φ, hφ⟩ := h (e.symm ∘ a) (e.symm ∘ b) ((Iso.isSArc_comp_iff e.symm).2 ha)
    ((Iso.isSArc_comp_iff e.symm).2 hb)
  refine ⟨RelIso.relIsoCongr e e φ, funext fun i => ?_⟩
  simpa using congrArg e (congrFun hφ i)

/-- `s`-arc-transitivity is invariant under graph isomorphism. -/
theorem Iso.isSArcTransitive_iff (e : G ≃g G') : G.IsSArcTransitive s ↔ G'.IsSArcTransitive s :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- An `s`-arc whose last vertex has at least two neighbours extends to an `(s + 1)`-arc. -/
theorem IsSArc.exists_isSArc_snoc (ha : G.IsSArc s a)
    (h : (G.neighborSet (a (Fin.last s))).Nontrivial) :
    ∃ v, G.IsSArc (s + 1) (Fin.snoc a v) := by
  obtain ⟨v, hv, hne⟩ := h.exists_ne (a ⟨s - 1, by omega⟩)
  refine ⟨v, isSArc_snoc_iff.2 ⟨ha, hv, fun i hi => ?_⟩⟩
  have hi' : i = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hi']
  exact hne.symm

/-- If every vertex has at least two neighbours, an `(s + 1)`-arc-transitive graph is
`s`-arc-transitive. -/
theorem IsSArcTransitive.of_succ_of_nontrivial (h : G.IsSArcTransitive (s + 1))
    (hG : ∀ v, (G.neighborSet v).Nontrivial) : G.IsSArcTransitive s := by
  rw [isSArcTransitive_iff] at h ⊢
  intro a b ha hb
  -- extend both arcs by one vertex; an automorphism carrying one extension to the other
  -- carries `a` to `b`
  obtain ⟨v, hv⟩ := ha.exists_isSArc_snoc (hG _)
  obtain ⟨w, hw⟩ := hb.exists_isSArc_snoc (hG _)
  obtain ⟨φ, hφ⟩ := h _ _ hv hw
  exact ⟨φ, funext fun i => by simpa using congrFun hφ i.castSucc⟩

/-- **Godsil–Royle, §4.1.** A locally finite `(s + 1)`-arc-transitive graph in which every vertex
has degree at least `2` is `s`-arc-transitive. The degree condition cannot be dropped: the star
`K_{1,3}` is `2`-arc-transitive but not arc-transitive. -/
theorem IsSArcTransitive.of_succ [G.LocallyFinite] (h : G.IsSArcTransitive (s + 1))
    (hdeg : ∀ v, 2 ≤ G.degree v) : G.IsSArcTransitive s :=
  h.of_succ_of_nontrivial fun v => by
    rw [← coe_neighborFinset]
    exact Finset.one_lt_card_iff_nontrivial.1 ((card_neighborFinset_eq_degree G v).symm ▸ hdeg v)

namespace Walk

/-- The vertex sequence of a walk is an arc exactly when no two consecutive edges of the walk
coincide, that is, when the walk does not backtrack. -/
theorem isSArc_getVert_iff {u v : V} (p : G.Walk u v) :
    G.IsSArc p.length (fun i => p.getVert i) ↔ p.edges.IsChain (· ≠ ·) := by
  rw [isChain_ne_edges_iff_getVert_ne, isSArc_iff]
  refine ⟨fun h i hi => h.2 ⟨i, by omega⟩ ⟨i + 2, by omega⟩ rfl,
    fun h => ⟨fun i => p.adj_getVert_succ i.isLt, fun i j hij => ?_⟩⟩
  rw [hij]
  exact h i (by have := j.isLt; omega)

end Walk

/-- The `s`-arcs are exactly the vertex sequences of the walks of length `s` in which no two
consecutive edges coincide. -/
theorem isSArc_iff_exists_walk : G.IsSArc s a ↔
    ∃ p : G.Walk (a 0) (a (Fin.last s)), p.length = s ∧ (∀ i : Fin (s + 1), p.getVert i = a i) ∧
      p.edges.IsChain (· ≠ ·) := by
  refine ⟨fun ha => ?_, fun ⟨p, hl, hp, hc⟩ => ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · obtain ⟨p, hl, hp⟩ := ((isWalkFrom_iff (G := G) (v₀ := a 0) a).2 ⟨rfl, ha.1⟩).exists_walk
    refine ⟨p, hl, hp, p.isChain_ne_edges_iff_getVert_ne.2 fun i hi => ?_⟩
    rw [hp ⟨i, by omega⟩, hp ⟨i + 2, by omega⟩]
    exact ha.ne rfl
  · rw [← hp i.castSucc, ← hp i.succ]
    exact p.adj_getVert_succ (by simp [hl])
  · rw [← hp i, ← hp j, hij]
    exact (p.isChain_ne_edges_iff_getVert_ne.1 hc) i (by have := j.isLt; omega)

end SimpleGraph
