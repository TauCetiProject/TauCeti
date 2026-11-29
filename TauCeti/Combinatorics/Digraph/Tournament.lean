/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Data.List.Chain

/-!
# Tournaments and their spanning paths

A tournament is a digraph with exactly one arc between any two distinct vertices and no loops
(J. W. Moon, *Topics on Tournaments*, 1968, §1). A spanning path of a digraph is a list of all its
vertices, without repetition, in which each entry has an arc to the next. A spanning cycle is a
cyclic permutation `σ` that moves every vertex and has an arc from each vertex `v` to `σ v`
(Moon, §4).

The main result is Rédei's theorem in its existence form: every tournament on a finite vertex
type has a spanning path (L. Rédei, 1934; Moon, §9). The proof inserts the vertices one at a time
into a path, and it uses only that any two distinct vertices are joined by an arc in at least one
direction, so it holds for every digraph with this property.

## Main definitions

* `Digraph.IsTournament`: the digraph has exactly one arc between any two distinct vertices.
* `Digraph.IsSpanningPath`: a list of vertices is a spanning path of the digraph.
* `Digraph.IsSpanningCycle`: a permutation of the vertices is a spanning cycle of the digraph.

## Main results

* `Digraph.exists_isSpanningPath`: a digraph on a finite vertex type in which any two distinct
  vertices are joined by an arc in at least one direction has a spanning path.
* `Digraph.IsTournament.exists_isSpanningPath`: every tournament on a finite vertex type has a
  spanning path.
* `Digraph.isTournament_of_asymm_of_trichotomous`: a digraph with an asymmetric and trichotomous
  adjacency relation is a tournament.
* `Digraph.IsSpanningPath.finite`, `Digraph.not_isSpanningPath_of_infinite`: a digraph with a
  spanning path has a finite vertex type.
* `Digraph.IsSpanningPath.length_eq`: a spanning path has one entry for each vertex.
* `Digraph.IsSpanningCycle.nontrivial`, `Digraph.not_isSpanningCycle_of_subsingleton`: a digraph
  with a spanning cycle has at least two vertices.
* `Digraph.IsSpanningPath.mono`, `Digraph.IsSpanningCycle.mono`: spanning paths and spanning
  cycles pass to digraphs with more arcs.
* `Digraph.isSpanningCycle_finRotate`: `finRotate` is a spanning cycle of the digraph of its arcs.
-/

public section

namespace Digraph

variable {W : Type*}

/-- A tournament is a digraph with exactly one arc between any two distinct vertices: no two
vertices have arcs in both directions, and any two distinct vertices have an arc in one direction.
In particular a tournament has no loops. -/
structure IsTournament (T : Digraph W) : Prop where
  /-- No two vertices of a tournament have arcs in both directions. -/
  asymm : ∀ ⦃u v⦄, T.Adj u v → ¬T.Adj v u
  /-- Any two distinct vertices of a tournament have an arc in one direction. -/
  adj_or_adj : ∀ ⦃u v⦄, u ≠ v → T.Adj u v ∨ T.Adj v u

/-- A spanning path of a digraph: a list of vertices without repetition that contains every vertex
and in which each entry has an arc to the next. -/
structure IsSpanningPath (D : Digraph W) (l : List W) : Prop where
  /-- A spanning path has no repeated vertex. -/
  nodup : l.Nodup
  /-- A spanning path contains every vertex. -/
  mem : ∀ v, v ∈ l
  /-- Each entry of a spanning path has an arc to the next. -/
  isChain : l.IsChain D.Adj

/-- A spanning cycle of a digraph: a cyclic permutation `σ` of the vertices that moves every vertex
and has an arc from each vertex `v` to `σ v`. -/
structure IsSpanningCycle (D : Digraph W) (σ : Equiv.Perm W) : Prop where
  /-- A spanning cycle is a cycle in the sense of `Equiv.Perm.IsCycle`. -/
  isCycle : σ.IsCycle
  /-- A spanning cycle moves every vertex. -/
  apply_ne : ∀ v, σ v ≠ v
  /-- A spanning cycle has an arc from each vertex to its image. -/
  adj : ∀ v, D.Adj v (σ v)

namespace IsTournament

variable {T : Digraph W}

/-- A tournament has no loops. -/
theorem not_adj_self (hT : T.IsTournament) (v : W) : ¬T.Adj v v :=
  fun h => hT.asymm h h

/-- The two endpoints of an arc of a tournament are distinct. -/
theorem ne_of_adj (hT : T.IsTournament) {u v : W} (h : T.Adj u v) : u ≠ v := by
  rintro rfl
  exact hT.not_adj_self u h

/-- Between two distinct vertices of a tournament there is an arc in one direction exactly when
there is none in the other. -/
theorem adj_iff_not_adj (hT : T.IsTournament) {u v : W} (h : u ≠ v) :
    T.Adj u v ↔ ¬T.Adj v u :=
  ⟨fun huv => hT.asymm huv, fun hvu => (hT.adj_or_adj h).resolve_right hvu⟩

end IsTournament

/-- A digraph whose adjacency relation is asymmetric and trichotomous is a tournament, for example
the digraph of the strict order `<` of a linear order. -/
theorem isTournament_of_asymm_of_trichotomous {T : Digraph W} [Std.Asymm T.Adj]
    [Std.Trichotomous T.Adj] : T.IsTournament where
  asymm u v := Std.Asymm.asymm u v
  adj_or_adj u v huv :=
    or_iff_not_and_not.2 fun h => huv (Std.Trichotomous.trichotomous u v h.1 h.2)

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
theorem finite (hl : D.IsSpanningPath l) : Finite W :=
  Set.finite_univ_iff.1 (l.finite_toSet.subset fun v _ => hl.mem v)

/-- A spanning path of a digraph has one entry for each vertex. -/
theorem length_eq (hl : D.IsSpanningPath l) : l.length = Nat.card W := by
  have := hl.finite
  have := Fintype.ofFinite W
  classical
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hl.nodup,
    Finset.eq_univ_of_forall fun v => List.mem_toFinset.2 (hl.mem v), Finset.card_univ]

/-- A spanning path of a digraph is a spanning path of every digraph with more arcs. -/
theorem mono {E : Digraph W} (hDE : D ≤ E) (hl : D.IsSpanningPath l) : E.IsSpanningPath l :=
  ⟨hl.nodup, hl.mem, hl.isChain.imp fun _ _ h => hDE h⟩

end IsSpanningPath

/-- A digraph on an infinite vertex type has no spanning path. -/
@[simp]
theorem not_isSpanningPath_of_infinite [Infinite W] {D : Digraph W} {l : List W} :
    ¬D.IsSpanningPath l := fun hl =>
  have := hl.finite
  not_finite W

/-- A digraph with a spanning cycle has at least two vertices. -/
theorem IsSpanningCycle.nontrivial {D : Digraph W} {σ : Equiv.Perm W}
    (hσ : D.IsSpanningCycle σ) : Nontrivial W := by
  obtain ⟨v, hv, -⟩ := hσ.isCycle
  exact ⟨σ v, v, hv⟩

/-- A digraph on a vertex type with at most one element has no spanning cycle. -/
@[simp]
theorem not_isSpanningCycle_of_subsingleton [Subsingleton W] {D : Digraph W}
    {σ : Equiv.Perm W} : ¬D.IsSpanningCycle σ := fun hσ =>
  not_nontrivial W hσ.nontrivial

/-- A spanning cycle of a digraph is a spanning cycle of every digraph with more arcs. -/
theorem IsSpanningCycle.mono {D E : Digraph W} {σ : Equiv.Perm W} (hDE : D ≤ E)
    (hσ : D.IsSpanningCycle σ) : E.IsSpanningCycle σ :=
  ⟨hσ.isCycle, hσ.apply_ne, fun v => hDE (hσ.adj v)⟩

/-- The rotation `finRotate (n + 2)` of `Fin (n + 2)` is a spanning cycle of the digraph whose arcs
go from each `i` to `finRotate (n + 2) i`. -/
theorem isSpanningCycle_finRotate (n : ℕ) :
    ({ Adj := fun i j => j = finRotate (n + 2) i } : Digraph (Fin (n + 2))).IsSpanningCycle
      (finRotate (n + 2)) where
  isCycle := isCycle_finRotate
  apply_ne i := Equiv.Perm.mem_support.1 (by simp [support_finRotate])
  adj _ := rfl

/-- A digraph on a finite vertex type in which any two distinct vertices are joined by an arc in
at least one direction has a spanning path. -/
theorem exists_isSpanningPath [Finite W] {D : Digraph W}
    (h : ∀ ⦃u v⦄, u ≠ v → D.Adj u v ∨ D.Adj v u) : ∃ l, D.IsSpanningPath l := by
  obtain ⟨l₀, hnd, hmem⟩ := Finite.exists_univ_list W
  obtain ⟨l, hl, hcl⟩ := (hnd.imp_of_mem fun _ _ huv => h huv).exists_perm_isChain
  exact ⟨l, hl.nodup_iff.2 hnd, fun v => hl.mem_iff.2 (hmem v), hcl⟩

/-- Rédei's theorem, existence form: every tournament on a finite vertex type has a spanning
path. -/
theorem IsTournament.exists_isSpanningPath [Finite W] {T : Digraph W} (hT : T.IsTournament) :
    ∃ l, T.IsSpanningPath l :=
  Digraph.exists_isSpanningPath hT.adj_or_adj

end Digraph
