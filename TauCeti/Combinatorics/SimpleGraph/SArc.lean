/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Combinatorics.SimpleGraph.Backtracking
public import TauCeti.Combinatorics.SimpleGraph.Transitive
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Index
import TauCeti.Combinatorics.SimpleGraph.Degree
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
* `SimpleGraph.sArcStabilizer`: the pointwise stabilizer of an `s`-arc in `G ≃g G`.

## Main results

* `SimpleGraph.isSArc_iff`, `SimpleGraph.isSArcTransitive_iff`: the two notions unfolded.
* `SimpleGraph.isSArc_zero`, `SimpleGraph.isSArc_one_iff`: every vertex is a `0`-arc, and a
  `1`-arc is a pair of adjacent vertices.
* `SimpleGraph.isSArc_snoc_iff`: when a vertex sequence extended by one vertex is an arc.
* `SimpleGraph.IsSArc.init`, `SimpleGraph.IsSArc.tail`, `SimpleGraph.IsSArc.rev`: prefix, suffix,
  and reversal of an `s`-arc.
* `SimpleGraph.card_sArcs_zero`, `SimpleGraph.mem_sArcStabilizer`,
  `SimpleGraph.card_aut_eq_card_sArcs_mul_card_sArcStabilizer`, `SimpleGraph.exists_sArc_from`:
  `0`-arc cardinality, `s`-arc stabilizer membership, orbit-stabilizer for `s`-arc-transitive
  graphs, and existence of `s`-arcs from any vertex when every vertex has degree at least `2`.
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
* `SimpleGraph.IsSArcTransitive.of_le_of_nontrivial`: if every vertex has at least two
  neighbours, `s`-arc-transitivity implies `t`-arc-transitivity for every `t ≤ s`.
* `SimpleGraph.IsSArcTransitive.of_le`: the same for a locally finite graph in which every
  vertex has degree at least `2`.
* `SimpleGraph.IsSArcTransitive.le_egirth`: **Tutte's girth bound**: a locally finite
  `s`-arc-transitive graph in which every vertex has degree at least `3` has `2s - 2 ≤ egirth`.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §4.1 and Lemma 4.1.3, p. 60.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Proposition 17.2,
  pp. 131–132.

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
  h.of_succ_of_nontrivial fun v => (neighborSet_nontrivial_iff_one_lt_degree v).2 (hdeg v)

/-- If every vertex has at least two neighbours, an `s`-arc-transitive graph is
`t`-arc-transitive for every `t ≤ s`. -/
theorem IsSArcTransitive.of_le_of_nontrivial (h : G.IsSArcTransitive s)
    (hG : ∀ v, (G.neighborSet v).Nontrivial) {t : ℕ} (hts : t ≤ s) : G.IsSArcTransitive t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
  induction k with
  | zero => exact h
  | succ k ih => exact ih (h.of_succ_of_nontrivial hG) (by omega)

/-- A locally finite `s`-arc-transitive graph in which every vertex has degree at least `2` is
`t`-arc-transitive for every `t ≤ s`. -/
theorem IsSArcTransitive.of_le [G.LocallyFinite] (h : G.IsSArcTransitive s)
    (hdeg : ∀ v, 2 ≤ G.degree v) {t : ℕ} (hts : t ≤ s) : G.IsSArcTransitive t :=
  h.of_le_of_nontrivial (fun v => (neighborSet_nontrivial_iff_one_lt_degree v).2 (hdeg v)) hts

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

/-! ### The girth of an `s`-arc-transitive graph

Let `c` be a shortest cycle, of length `g`, and `2 ≤ s ≤ g`. The first `s + 1` vertices of `c`
form an `s`-arc. Replacing its last vertex by a third neighbour of the vertex before gives another
`s`-arc, and an automorphism `φ` carries the first to the second. The rest of `c` from position
`s - 1` on and its image under `φ` are then two different paths of length `g - s + 1` between the
same two vertices. Their union contains a cycle of length at most `2 (g - s + 1)`, so
`g ≤ 2 (g - s + 1)`. -/

/-- On a cycle of length at least `s`, the first `s + 1` vertices form an `s`-arc. -/
private theorem Walk.IsCycle.isSArc_getVert {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hsg : s ≤ c.length) : G.IsSArc s fun i ↦ c.getVert i :=
  isSArc_iff.2 ⟨fun i ↦ c.adj_getVert_succ (by have := i.isLt; simp only [Fin.val_castSucc]; omega),
    fun i j hij ↦ by
    rw [hij]
    simpa using hc.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega)⟩

/-- On a cycle of length at least `s`, the first `s` vertices followed by a neighbour `w` of
the vertex at position `s - 1`, other than the vertex at position `s - 2`, form an `s`-arc. -/
private theorem Walk.IsCycle.isSArc_ite {u w : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hsg : s ≤ c.length) (hw : G.Adj (c.getVert (s - 1)) w)
    (hw' : w ≠ c.getVert (s - 2)) :
    G.IsSArc s fun i ↦ if (i : ℕ) = s then w else c.getVert i := by
  refine isSArc_iff.2 ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Fin.val_castSucc, Fin.val_succ, i.isLt.ne, ↓reduceIte]
    split_ifs with h
    · rw [show (i : ℕ) = s - 1 by omega]
      exact hw
    · exact c.adj_getVert_succ (by omega)
  · simp only [show (i : ℕ) ≠ s by omega, ↓reduceIte, hij]
    split_ifs with h
    · rw [show (i : ℕ) = s - 2 by omega]
      exact fun he ↦ hw' he.symm
    · simpa using hc.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega)

/-- The key step: if `G` is `s`-arc-transitive of minimum degree at least `3` and has girth `g`,
then `2s ≤ g + 2`. -/
private theorem two_mul_le_add_two_of_egirth_eq [G.LocallyFinite]
    (hs : G.IsSArcTransitive s) (h3 : ∀ v, 3 ≤ G.degree v) {g : ℕ} (hg : G.egirth = g) :
    2 * s ≤ g + 2 := by
  classical
  obtain ⟨u, c, hc, hgc⟩ :=
    exists_egirth_eq_length.2 (egirth_eq_top.not.1 (hg ▸ ENat.natCast_ne_top g))
  rw [hg, Nat.cast_inj] at hgc
  subst hgc
  have := hc.three_le_length
  -- it suffices to treat `2 ≤ s ≤ g`, passing from `s` to `min s g`
  suffices key : ∀ s, G.IsSArcTransitive s → 2 ≤ s → s ≤ c.length → 2 * s ≤ c.length + 2 by
    by_contra! hlt
    have := key _ (hs.of_le (fun v ↦ (h3 v).trans' (by omega)) (min_le_left s c.length))
      (by omega) (min_le_right _ _)
    omega
  intro s hs h2s hsg
  -- a third neighbour `w` of the vertex at position `s - 1`
  have hcard : ({c.getVert (s - 2), c.getVert s} : Finset V).card <
      (G.neighborFinset (c.getVert (s - 1))).card := by
    rw [card_neighborFinset_eq_degree]
    exact Finset.card_le_two.trans_lt (by have := h3 (c.getVert (s - 1)); omega)
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [mem_neighborFinset] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
  -- the `s`-arc along `c`, and the one turning to `w` at its end
  obtain ⟨φ, hφ⟩ :=
    isSArcTransitive_iff.1 hs _ _ (hc.isSArc_getVert hsg) (hc.isSArc_ite hsg hw hw'.1)
  have hφ' (i : ℕ) (hi : i ≤ s) : φ (c.getVert i) = if i = s then w else c.getVert i := by
    simpa using congrFun hφ ⟨i, by omega⟩
  have hφ0 : φ u = u := by simpa [show 0 ≠ s by omega] using hφ' 0 (by omega)
  have hφ1 : φ (c.getVert (s - 1)) = c.getVert (s - 1) := by
    simpa [show s - 1 ≠ s by omega] using hφ' (s - 1) (by omega)
  -- two different paths from position `s - 1` of `c` to `u`
  have hp : (c.drop (s - 1)).IsPath := hc.isPath_drop (by omega)
  have hq : (((c.drop (s - 1)).map φ.toHom).copy hφ1 hφ0).IsPath :=
    (Walk.isPath_copy _ _ _).2 (hp.map φ.injective)
  have hpq : c.drop (s - 1) ≠ ((c.drop (s - 1)).map φ.toHom).copy hφ1 hφ0 := fun h ↦ by
    have h1 := congrArg (fun p ↦ Walk.getVert p 1) h
    simp only [Walk.getVert_copy, Walk.getVert_map, Walk.drop_getVert,
      show s - 1 + 1 = s by omega, Embedding.coe_toHom, RelIso.coe_toRelEmbedding] at h1
    simp only [hφ' s le_rfl, ↓reduceIte] at h1
    exact hw'.2 h1.symm
  obtain ⟨_, _, _, c', hc', hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hpq
  have hle := hc'.egirth_le_length
  rw [hg, Nat.cast_le] at hle
  simp only [Walk.length_copy, Walk.length_map, Walk.drop_length] at hlen
  omega

/-- **Tutte's girth bound** (Godsil–Royle, Lemma 4.1.3; Biggs, Proposition 17.2). A locally
finite `s`-arc-transitive graph in which every vertex has degree at least `3` has extended girth
at least `2s - 2`; a graph without cycles has `egirth = ⊤`. The degree condition cannot be
dropped: a cycle graph is `s`-arc-transitive for every `s`. -/
theorem IsSArcTransitive.le_egirth [G.LocallyFinite] (hs : G.IsSArcTransitive s)
    (h3 : ∀ v, 3 ≤ G.degree v) : ((2 * s - 2 : ℕ) : ℕ∞) ≤ G.egirth := by
  rcases eq_or_ne G.egirth ⊤ with hg | hg
  · simp [hg]
  obtain ⟨g, hg⟩ := ENat.ne_top_iff_exists.1 hg
  rw [← hg, Nat.cast_le]
  have := two_mul_le_add_two_of_egirth_eq hs h3 hg.symm
  omega


/-- Dropping the last vertex of an `(s + 1)`-arc gives an `s`-arc. -/
theorem IsSArc.init {s : ℕ} {a : Fin (s + 2) → V} (ha : G.IsSArc (s + 1) a) :
    G.IsSArc s (Fin.init a) := by
  have h := ha
  rw [← Fin.snoc_init_self a] at h
  exact (isSArc_snoc_iff.1 h).1

/-- Dropping the first vertex of an `(s + 1)`-arc gives an `s`-arc. -/
theorem IsSArc.tail {s : ℕ} {a : Fin (s + 2) → V} (ha : G.IsSArc (s + 1) a) :
    G.IsSArc s (fun i => a i.succ) := by
  rw [isSArc_iff]
  refine ⟨fun i => ha.adj i.succ, fun i j hij => ?_⟩
  exact ha.ne (i := i.succ) (j := j.succ) (by simp; omega)

/-- Reversing an `s`-arc gives an `s`-arc. -/
theorem IsSArc.rev {s : ℕ} {a : Fin (s + 1) → V} (ha : G.IsSArc s a) :
    G.IsSArc s (fun i => a i.rev) := by
  rw [isSArc_iff]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h := (ha.adj i.rev).symm
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp [Fin.rev]; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp [Fin.rev]
    rwa [h1, h2]
  · intro heq
    exact ha.ne (i := j.rev) (j := i.rev) (by simp [Fin.rev]; omega) heq.symm

/-- The number of `0`-arcs equals the number of vertices. -/
theorem card_sArcs_zero : Nat.card (G.sArcs 0) = Nat.card V := by
  let e : G.sArcs 0 ≃ V :=
    { toFun := fun a => a.val 0
      invFun := fun v => ⟨fun _ => v, mem_sArcs.2 (isSArc_zero _)⟩
      left_inv := fun a => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- The pointwise stabilizer of an `s`-arc. -/
def sArcStabilizer (G : SimpleGraph V) {s : ℕ} (a : G.sArcs s) : Subgroup (G ≃g G) :=
  MulAction.stabilizer (G ≃g G) a

/-- An automorphism stabilizes an `s`-arc iff it fixes each of its vertices. -/
@[simp]
theorem mem_sArcStabilizer {s : ℕ} {a : G.sArcs s} {φ : G ≃g G} :
    φ ∈ G.sArcStabilizer a ↔ ∀ i, φ (a.val i) = a.val i := by
  rw [sArcStabilizer, MulAction.mem_stabilizer_iff]
  simp [Subtype.ext_iff, funext_iff]

/-- Orbit-stabilizer for `s`-arcs of an `s`-arc-transitive graph. -/
theorem card_aut_eq_card_sArcs_mul_card_sArcStabilizer {s : ℕ}
    (hs : G.IsSArcTransitive s) (a : G.sArcs s) :
    Nat.card (G ≃g G) = Nat.card (G.sArcs s) * Nat.card (G.sArcStabilizer a) := by
  have : MulAction.IsPretransitive (G ≃g G) (G.sArcs s) :=
    isSArcTransitive_iff_isPretransitive.1 hs
  rw [sArcStabilizer, ← Subgroup.card_mul_index (MulAction.stabilizer (G ≃g G) a),
    MulAction.index_stabilizer_of_transitive, mul_comm]

/-- In a locally finite graph where every vertex has degree at least `2`, there exists an
`s`-arc starting at any vertex. -/
theorem exists_sArc_from [G.LocallyFinite] (hdeg : ∀ v, 2 ≤ G.degree v) (v : V) :
    ∀ s, ∃ a : Fin (s + 1) → V, G.IsSArc s a ∧ a 0 = v := by
  intro s
  induction s with
  | zero => exact ⟨fun _ => v, isSArc_zero _, rfl⟩
  | succ s ih =>
    obtain ⟨a, ha, h0⟩ := ih
    have hnt : (G.neighborSet (a (Fin.last s))).Nontrivial :=
      (neighborSet_nontrivial_iff_one_lt_degree _).2 (by have := hdeg (a (Fin.last s)); omega)
    obtain ⟨w, hw⟩ := ha.exists_isSArc_snoc hnt
    exact ⟨Fin.snoc a w, hw, by rw [Fin.snoc_apply_zero]; exact h0⟩

end SimpleGraph
