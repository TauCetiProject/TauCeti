/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Combinatorics.Digraph.Basic
import TauCeti.Data.List.Sort
import TauCeti.GroupTheory.Perm.Cycle.Induction
import TauCeti.GroupTheory.Perm.Fin

/-!
# Spanning paths and spanning cycles of digraphs

A spanning path of a digraph is a list of all its vertices, without repetition, in which each
entry has an arc to the next. A spanning cycle is a permutation `σ` that is a single cycle on all
of the vertices, on a vertex type with at least two elements, and has an arc from each vertex `v`
to `σ v`. Equivalently, `σ` is a cycle in the sense of `Equiv.Perm.IsCycle` that moves every
vertex (J. W. Moon, *Topics on Tournaments*, 1968, §4).

A digraph on a finite vertex type in which any two distinct vertices are joined by an arc in at
least one direction has a spanning path. The proof inserts the vertices one at a time into a
path, with `List.insertionSort`.

## Main definitions

* `Digraph.IsSpanningPath`: a list of vertices is a spanning path of the digraph.
* `Digraph.IsSpanningCycle`: a permutation of the vertices is a spanning cycle of the digraph.

## Main results

* `Digraph.exists_isSpanningPath`: a digraph on a finite vertex type in which any two distinct
  vertices are joined by an arc in at least one direction has a spanning path.
* `Digraph.IsSpanningPath.finite`, `Digraph.not_isSpanningPath_of_infinite`: a digraph with a
  spanning path has a finite vertex type.
* `Digraph.IsSpanningPath.length_eq`: a spanning path has one entry for each vertex.
* `Digraph.card_isSpanningPath_of_subsingleton`: a digraph on at most one vertex has exactly
  one spanning path, the empty path when the vertex type is empty.
* `Digraph.isSpanningPath_iff_perm`, `Digraph.card_isSpanningPath_eq_length_filter_permutations'`:
  given a list `L` of all vertices without repetition, the spanning paths are the permutations of
  `L` along which each entry has an arc to the next, so they are counted by filtering
  `L.permutations'`.
* `Digraph.isSpanningCycle_iff_isCycle`: a spanning cycle is a cycle in the sense of
  `Equiv.Perm.IsCycle` that moves every vertex and has an arc from each vertex to its image.
* `Digraph.not_isSpanningCycle_of_subsingleton`, `Digraph.not_isSpanningCycle_one`: a digraph on
  at most one vertex has no spanning cycle, and the identity is never a spanning cycle.
* `Digraph.IsSpanningPath.mono`, `Digraph.IsSpanningCycle.mono`: a spanning path or a spanning
  cycle of `D` is one of each digraph `E` on the same vertices with `D ≤ E`, that is, each digraph
  that contains every arc of `D`.
* `Digraph.IsSpanningCycle.forall_reflTransGen_adj`: a finite digraph with a spanning cycle is
  strongly connected.
* `Digraph.isSpanningCycle_finRotate`: for `2 ≤ n`, `finRotate n` is a spanning cycle of the
  digraph on `Fin n` whose arcs go from each `i` to `finRotate n i`.
-/

public section

namespace Digraph

variable {W : Type*}

/-- A spanning path of a digraph: a list of vertices without repetition that contains every vertex
and in which each entry has an arc to the next. -/
@[mk_iff]
structure IsSpanningPath (D : Digraph W) (l : List W) : Prop where
  /-- A spanning path has no repeated vertex. -/
  nodup : l.Nodup
  /-- A spanning path contains every vertex. -/
  mem : ∀ v, v ∈ l
  /-- Each entry of a spanning path has an arc to the next. -/
  isChain : l.IsChain D.Adj

/-- A spanning cycle of a digraph: a permutation `σ` that is a single cycle on all of the vertices,
on a vertex type with at least two elements, with an arc from each vertex `v` to `σ v`. -/
@[mk_iff]
structure IsSpanningCycle (D : Digraph W) (σ : Equiv.Perm W) : Prop where
  /-- A spanning cycle is a single cycle on all of the vertices. -/
  isCycleOn : σ.IsCycleOn Set.univ
  /-- A digraph with a spanning cycle has at least two vertices. -/
  nontrivial : Nontrivial W
  /-- A spanning cycle has an arc from each vertex to its image. -/
  adj : ∀ v, D.Adj v (σ v)

/-- The empty list is a spanning path exactly when the vertex type is empty. -/
@[simp]
theorem isSpanningPath_nil_iff {D : Digraph W} : D.IsSpanningPath [] ↔ IsEmpty W :=
  ⟨fun hl => ⟨fun v => by simpa using hl.mem v⟩,
    fun _ => ⟨List.nodup_nil, isEmptyElim, List.isChain_nil⟩⟩

/-- The list of one vertex is a spanning path exactly when the vertex type has at most one
element. -/
@[simp]
theorem isSpanningPath_singleton_iff {D : Digraph W} {v : W} :
    D.IsSpanningPath [v] ↔ Subsingleton W :=
  ⟨fun hl => ⟨fun a b =>
      (List.mem_singleton.1 (hl.mem a)).trans (List.mem_singleton.1 (hl.mem b)).symm⟩,
    fun _ => ⟨List.nodup_singleton v, fun w => List.mem_singleton.2 (Subsingleton.elim w v),
      List.isChain_singleton v⟩⟩

namespace IsSpanningPath

variable {D : Digraph W} {l : List W}

/-- A digraph with a spanning path has a finite vertex type. -/
theorem finite (hl : D.IsSpanningPath l) : Finite W := by
  classical
  exact (Fintype.ofList l hl.mem).finite

/-- A spanning path of a digraph has one entry for each vertex. -/
theorem length_eq (hl : D.IsSpanningPath l) : l.length = Nat.card W := by
  classical
  let := Fintype.ofList l hl.mem
  have hfull : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun v => List.mem_toFinset.2 (hl.mem v)
  simpa [hfull, Nat.card_eq_fintype_card] using (List.toFinset_card_of_nodup hl.nodup).symm

/-- A spanning path of a digraph `D` is a spanning path of each digraph `E` on the same vertices
with `D ≤ E`, that is, each digraph that contains every arc of `D`. -/
theorem mono {E : Digraph W} (hDE : D ≤ E) (hl : D.IsSpanningPath l) : E.IsSpanningPath l :=
  ⟨hl.nodup, hl.mem, hl.isChain.imp fun _ _ => adj_of_le hDE⟩

end IsSpanningPath

/-- A digraph on an infinite vertex type has no spanning path. -/
@[simp]
theorem not_isSpanningPath_of_infinite [Infinite W] {D : Digraph W} {l : List W} :
    ¬D.IsSpanningPath l := fun hl =>
  have := hl.finite
  not_finite W

namespace IsSpanningCycle

variable {D : Digraph W} {σ : Equiv.Perm W}

/-- A spanning cycle moves every vertex. -/
theorem apply_ne (hσ : D.IsSpanningCycle σ) (v : W) : σ v ≠ v :=
  have := hσ.nontrivial
  hσ.isCycleOn.apply_ne Set.nontrivial_univ (Set.mem_univ v)

/-- A spanning cycle is a cycle in the sense of `Equiv.Perm.IsCycle`. -/
theorem isCycle (hσ : D.IsSpanningCycle σ) : σ.IsCycle :=
  have := hσ.nontrivial
  Equiv.Perm.isCycle_iff_exists_isCycleOn.2
    ⟨Set.univ, Set.nontrivial_univ, hσ.isCycleOn, fun _ _ => Set.mem_univ _⟩

/-- A spanning cycle of a digraph `D` is a spanning cycle of each digraph `E` on the same vertices
with `D ≤ E`, that is, each digraph that contains every arc of `D`. -/
theorem mono {E : Digraph W} (hDE : D ≤ E) (hσ : D.IsSpanningCycle σ) : E.IsSpanningCycle σ :=
  ⟨hσ.isCycleOn, hσ.nontrivial, fun v => adj_of_le hDE (hσ.adj v)⟩

/-- Every vertex of a finite digraph with a spanning cycle is reachable from every other vertex. -/
theorem forall_reflTransGen_adj [Finite W]
    (hσ : D.IsSpanningCycle σ) (u v : W) : Relation.ReflTransGen D.Adj u v :=
  hσ.isCycleOn.induction (Set.toFinite _) (Set.mem_univ u) .refl
    (fun x _ hx => hx.tail (hσ.adj x)) (Set.mem_univ v)

end IsSpanningCycle

/-- A permutation is a spanning cycle of a digraph exactly when it is a cycle in the sense of
`Equiv.Perm.IsCycle` that moves every vertex and has an arc from each vertex to its image. -/
theorem isSpanningCycle_iff_isCycle {D : Digraph W} {σ : Equiv.Perm W} :
    D.IsSpanningCycle σ ↔ σ.IsCycle ∧ ∀ v, σ v ≠ v ∧ D.Adj v (σ v) := by
  refine ⟨fun hσ => ⟨hσ.isCycle, fun v => ⟨hσ.apply_ne v, hσ.adj v⟩⟩, fun ⟨hc, h⟩ => ?_⟩
  have hsupp : {x | σ x ≠ x} = Set.univ := Set.eq_univ_of_forall fun v => (h v).1
  exact ⟨hsupp ▸ hc.isCycleOn,
    not_subsingleton_iff_nontrivial.1 fun _ => hc.ne_one (Subsingleton.elim _ _),
    fun v => (h v).2⟩

/-- A digraph on a vertex type with at most one element has no spanning cycle. -/
@[simp]
theorem not_isSpanningCycle_of_subsingleton [Subsingleton W] {D : Digraph W}
    {σ : Equiv.Perm W} : ¬D.IsSpanningCycle σ := fun hσ =>
  not_nontrivial W hσ.nontrivial

/-- The identity permutation is not a spanning cycle of any digraph. -/
@[simp]
theorem not_isSpanningCycle_one {D : Digraph W} : ¬D.IsSpanningCycle 1 := fun hσ =>
  Equiv.Perm.not_isCycle_one hσ.isCycle

/-- For `2 ≤ n`, the rotation `finRotate n` of `Fin n` is a spanning cycle of the digraph whose
arcs go from each `i` to `finRotate n i`. -/
theorem isSpanningCycle_finRotate {n : ℕ} (hn : 2 ≤ n) :
    ({ Adj := fun i j => j = finRotate n i } : Digraph (Fin n)).IsSpanningCycle
      (finRotate n) where
  isCycleOn := TauCeti.isCycleOn_finRotate
  nontrivial := Fin.nontrivial_iff_two_le.2 hn
  adj _ := rfl

/-- A digraph on a finite vertex type in which any two distinct vertices are joined by an arc in
at least one direction has a spanning path. -/
theorem exists_isSpanningPath [Finite W] {D : Digraph W}
    (h : ∀ ⦃u v⦄, u ≠ v → D.Adj u v ∨ D.Adj v u) : ∃ l, D.IsSpanningPath l := by
  obtain ⟨l₀, hnd, hmem⟩ := Finite.exists_univ_list W
  obtain ⟨l, hl, hcl⟩ := (hnd.imp_of_mem fun _ _ huv => h huv).exists_perm_isChain
  exact ⟨l, hl.nodup_iff.2 hnd, fun v => hl.mem_iff.2 (hmem v), hcl⟩

/-- A digraph on at most one vertex has exactly one spanning path, including the empty path
when the vertex type is empty. -/
@[simp]
theorem card_isSpanningPath_of_subsingleton {W : Type*} [Subsingleton W] (D : Digraph W) :
    Nat.card {l : List W // D.IsSpanningPath l} = 1 := by
  obtain ⟨l, hl⟩ := Digraph.exists_isSpanningPath (D := D)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨l, hl⟩, ?_⟩
  rintro ⟨m, hm⟩
  exact Subtype.ext (List.length_injective (hm.length_eq.trans hl.length_eq.symm))

/-- Given a list `L` of all the vertices without repetition, a list is a spanning path exactly
when it is a permutation of `L` in which each entry has an arc to the next. -/
theorem isSpanningPath_iff_perm {D : Digraph W} {L l : List W} (hL : L.Nodup)
    (hmem : ∀ v, v ∈ L) : D.IsSpanningPath l ↔ l.Perm L ∧ l.IsChain D.Adj := by
  refine ⟨fun hl => ⟨(List.perm_ext_iff_of_nodup hl.nodup hL).2 fun v => ?_, hl.isChain⟩,
    fun ⟨hp, hc⟩ => ⟨hp.nodup_iff.2 hL, fun v => hp.mem_iff.2 (hmem v), hc⟩⟩
  simp [hl.mem v, hmem v]

/-- Given a list `L` of all the vertices without repetition, the spanning paths of a digraph are
counted by the permutations of `L` in which each entry has an arc to the next. Since
`List.permutations'` is defined by structural recursion, the right-hand side can be evaluated by
`decide` for an explicit digraph on an explicit list of vertices. -/
theorem card_isSpanningPath_eq_length_filter_permutations' (D : Digraph W) [DecidableRel D.Adj]
    {L : List W} (hL : L.Nodup) (hmem : ∀ v, v ∈ L) :
    Nat.card {l : List W // D.IsSpanningPath l} =
      (L.permutations'.filter fun l => l.IsChain D.Adj).length := by
  classical
  set M := L.permutations'.filter fun l => l.IsChain D.Adj
  have hM : M.Nodup :=
    ((List.permutations_perm_permutations' L).nodup_iff.1 (List.nodup_permutations L hL)).filter _
  have hmemM : ∀ l, l ∈ M.toFinset ↔ D.IsSpanningPath l := fun l => by
    simp [M, List.mem_permutations', isSpanningPath_iff_perm hL hmem]
  rw [← List.toFinset_card_of_nodup hM, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun l => (hmemM l).symm)

end Digraph
