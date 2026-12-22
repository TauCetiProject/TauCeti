/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Hamiltonian.Basic
public import TauCeti.Combinatorics.Digraph.Basic

/-!
# Tournaments and their spanning paths

A tournament is a digraph with exactly one arc between any two distinct vertices and no loops
(J. W. Moon, *Topics on Tournaments*, 1968, §1). Its adjacency relation is asymmetric
(`Std.Asymm`) and trichotomous (`Std.Trichotomous`).

The main result is Rédei's theorem in its existence form: every tournament on a finite vertex
type has a spanning path (L. Rédei, 1934; Moon, §9; R. Diestel, *Graph Theory*, sixth edition,
2025, Chapter 10, Exercise 1). The proof is the classical induction, which inserts each vertex
into a spanning path of the vertices before it, in the form of `Digraph.exists_isSpanningPath`.

## Main definitions

* `Digraph.IsTournament`: the digraph has exactly one arc between any two distinct vertices and
  no loops.

## Main results

* `Digraph.IsTournament.exists_isSpanningPath`: every tournament on a finite vertex type has a
  spanning path.
* `Digraph.isTournament_of_asymm_of_trichotomous`: a digraph with an asymmetric and trichotomous
  adjacency relation is a tournament.
* `Digraph.isTournament_iff_forall`: a digraph is a tournament exactly when no two vertices have
  arcs in both directions and any two distinct vertices have an arc in one direction.
* `Digraph.IsTournament.adj_or_adj`, `Digraph.IsTournament.adj_iff_not_adj`: between two distinct
  vertices of a tournament there is an arc in exactly one direction.
-/

public section

namespace Digraph

variable {W : Type*}

/-- A tournament is a digraph with exactly one arc between any two distinct vertices and no loops:
its adjacency relation is asymmetric, so no two vertices have arcs in both directions and no
vertex has a loop, and trichotomous, so any two distinct vertices have an arc in one direction. -/
@[mk_iff]
structure IsTournament (T : Digraph W) : Prop extends Std.Asymm T.Adj, Std.Trichotomous T.Adj

namespace IsTournament

variable {T : Digraph W}

/-- Any two distinct vertices of a tournament have an arc in one direction. -/
theorem adj_or_adj (hT : T.IsTournament) {u v : W} (h : u ≠ v) : T.Adj u v ∨ T.Adj v u :=
  have := hT.toTrichotomous
  Std.Trichotomous.rel_or_eq_or_rel_swap.imp_right fun h' => h'.resolve_left h

/-- A tournament has no loops. -/
@[simp]
theorem not_adj_self (hT : T.IsTournament) (v : W) : ¬T.Adj v v :=
  have := hT.toAsymm
  Std.Irrefl.irrefl v

/-- The two endpoints of an arc of a tournament are distinct. -/
@[grind →]
theorem ne_of_adj (hT : T.IsTournament) {u v : W} (h : T.Adj u v) : u ≠ v :=
  have := hT.toAsymm
  ne_of_irrefl h

/-- Between two distinct vertices of a tournament there is an arc in one direction exactly when
there is none in the other. -/
theorem adj_iff_not_adj (hT : T.IsTournament) {u v : W} (h : u ≠ v) :
    T.Adj u v ↔ ¬T.Adj v u :=
  ⟨fun huv => hT.asymm u v huv, fun hvu => (hT.adj_or_adj h).resolve_right hvu⟩

/-- Every induced subdigraph of a tournament is a tournament. -/
theorem induce (hT : T.IsTournament) (S : Set W) : (T.induce S).IsTournament where
  asymm _ _ hab hba := hT.asymm _ _ (induce_adj.mp hab) (induce_adj.mp hba)
  trichotomous a b hab hba := Subtype.ext (hT.trichotomous a.val b.val
    (fun h => hab (induce_adj.mpr h)) (fun h => hba (induce_adj.mpr h)))

/-- Rédei's theorem, existence form: every tournament on a finite vertex type has a spanning
path. -/
theorem exists_isSpanningPath [Finite W] (hT : T.IsTournament) : ∃ l, T.IsSpanningPath l :=
  Digraph.exists_isSpanningPath fun _ _ h => hT.adj_or_adj h

end IsTournament

/-- A digraph whose adjacency relation is asymmetric and trichotomous is a tournament, for example
the digraph of the strict order `<` of a linear order. -/
theorem isTournament_of_asymm_of_trichotomous {T : Digraph W} [Std.Asymm T.Adj]
    [Std.Trichotomous T.Adj] : T.IsTournament :=
  ⟨inferInstance, inferInstance⟩

/-- A digraph is a tournament exactly when no two vertices have arcs in both directions and any
two distinct vertices have an arc in one direction. -/
theorem isTournament_iff_forall {T : Digraph W} :
    T.IsTournament ↔
      (∀ u v, T.Adj u v → ¬T.Adj v u) ∧ ∀ u v, u ≠ v → T.Adj u v ∨ T.Adj v u :=
  ⟨fun hT => ⟨hT.asymm, fun _ _ h => hT.adj_or_adj h⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨h₁⟩, ⟨fun u v huv hvu => Classical.byContradiction fun h => (h₂ u v h).elim huv hvu⟩⟩⟩

end Digraph
