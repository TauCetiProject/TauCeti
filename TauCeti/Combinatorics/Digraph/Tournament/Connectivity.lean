/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Basic

/-!
# Strong connectivity of tournaments

A tournament is strongly connected exactly when there is no partition into two nonempty parts
with all arcs between the parts pointing in one direction. In particular, every vertex of a
nontrivial strongly connected tournament lies on a directed triangle. These are the cut criterion
and the initial cycle used to extend directed cycles in proofs of Camion's theorem.

The results hold without a finiteness assumption. They follow J. W. Moon,
*Topics on Tournaments* (1968), Theorem 2, p. 6, and the base case of Theorem 3, p. 7.
-/

public section

namespace Digraph

open Relation

variable {V : Type*} {T : Digraph V}

namespace IsTournament

/-- A tournament is strongly connected exactly when no nonempty proper vertex set is dominated
by its complement. The two parts of the partition are `S` and `Sᶜ`. -/
theorem forall_reflTransGen_adj_iff_not_exists_dominating_partition (hT : T.IsTournament) :
    (∀ v w, ReflTransGen T.Adj v w) ↔
      ¬∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
        ∀ u ∈ S, ∀ v ∈ Sᶜ, T.Adj v u := by
  constructor
  · rintro h ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, hS⟩
    have hclosed : ∀ {v}, ReflTransGen T.Adj a v → v ∈ S := by
      intro v hv
      induction hv with
      | refl => exact ha
      | @tail v w _ hvw ih =>
        by_contra hw
        exact hT.asymm v w hvw (hS v ih w hw)
    exact hb (hclosed (h a b))
  · intro h a b
    by_contra hab
    -- The vertices reachable from `a` form a proper part with no outgoing arc.
    apply h
    refine ⟨{v | ReflTransGen T.Adj a v}, ⟨a, .refl⟩, ⟨b, hab⟩, ?_⟩
    intro u hu v hv
    apply (hT.adj_iff_not_adj ?_).2
    · intro huv
      exact hv (hu.tail huv)
    · rintro rfl
      exact hv hu

/-- Every vertex of a nontrivial strongly connected tournament lies on a directed triangle.
The three adjacency statements imply that its three vertices are distinct. -/
theorem exists_adj_adj_adj [Nontrivial V] (hT : T.IsTournament)
    (h : ∀ v w, ReflTransGen T.Adj v w) (x : V) :
    ∃ u v, T.Adj x u ∧ T.Adj u v ∧ T.Adj v x := by
  classical
  obtain ⟨y, hy⟩ := exists_ne x
  obtain hxy | ⟨u, hxu, _⟩ := (h x y).cases_head
  · exact (hy hxy.symm).elim
  · by_contra htriangle
    apply (hT.forall_reflTransGen_adj_iff_not_exists_dominating_partition.1 h)
    refine ⟨{v | T.Adj x v}, ⟨u, hxu⟩, ⟨x, hT.not_adj_self x⟩, ?_⟩
    intro a ha b hb
    by_cases hbx : b = x
    · subst b
      exact ha
    · have hba : T.Adj b x := (hT.adj_iff_not_adj hbx).2 hb
      apply (hT.adj_iff_not_adj ?_).2
      · intro hab
        exact htriangle ⟨a, b, ha, hab, hba⟩
      · rintro rfl
        exact hb ha

end IsTournament

end Digraph
