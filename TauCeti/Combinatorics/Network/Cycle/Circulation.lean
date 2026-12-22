/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Decomposition
public import TauCeti.Combinatorics.Network.Degree
public import TauCeti.Combinatorics.Network.DirectedCycle

/-!
# Directed cycles through circulations and balanced arrow families

Every arrow carrying a positive value in a nonnegative circulation lies on a directed cycle: in a
path–cycle decomposition of the circulation there are no paths, so some cycle component traverses
the arrow. The constant assignment `1` of a finite arrow family is a circulation exactly when the
family is balanced, that is, when every vertex has equal in-degree and out-degree. Hence every
arrow of a balanced family lies on a directed cycle.

An arrow from `x` to `y` on a directed cycle can be traversed backwards by a directed walk from `y`
to `x`. So in a balanced family a zigzag of arrows, each traversed in either direction, can be
replaced by a directed walk with the same endpoints: two vertices are joined by a zigzag exactly
when one reaches the other by a directed walk, and the family is weakly connected exactly when it
is strongly connected. In particular, in a balanced family in which any two vertices of positive
out-degree are joined by a zigzag, as in Euler's criterion
(`TauCeti.ArrowWalk.exists_isEulerianCircuit_iff`), any two such vertices are joined by a directed
walk. Loops and parallel arrows are allowed throughout, and no vertex needs positive degree.

## Main results

* `TauCeti.IsCirculation.liesOnCycle_of_pos`: an arrow of positive value in a nonnegative
  circulation lies on a directed cycle.
* `TauCeti.ArrowWalk.liesOnCycle_of_forall_inDegree_eq_outDegree`: every arrow of a balanced
  finite arrow family lies on a directed cycle.
* `TauCeti.nonempty_arrowWalk_iff_reflTransGen_of_forall_inDegree_eq_outDegree`: in a balanced
  finite arrow family, directed reachability is reachability by zigzags.
* `TauCeti.isStronglyConnected_iff_of_forall_inDegree_eq_outDegree`: a balanced finite arrow family
  is strongly connected exactly when it is weakly connected.

## References

* R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory, Algorithms, and
  Applications*, Prentice Hall, 1993, Section 3.5 (flow decomposition into paths and cycles).
* J. Bang-Jensen, G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd ed., Springer,
  2009, Section 5.3 (arrows on cycles and strong connectivity).
-/

public section

namespace TauCeti

open Relation

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ x y, Fintype (Q x y)]

/-- Every arrow of positive value in a nonnegative circulation lies on a directed cycle. -/
theorem IsCirculation.liesOnCycle_of_pos {K : Type*} [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] {f : Assignment Q K} (hf : IsCirculation f) (hnonneg : 0 ≤ f)
    {x y : V} (e : Q x y) (he : 0 < f e) : ArrowWalk.LiesOnCycle e := by
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition hnonneg
  obtain ⟨c, hc, hmem⟩ := (D.pos_iff_exists_mem_cycles hf ⟨x, y, e⟩).1 he
  exact (ArrowWalk.liesOnCycle_def e).2 ⟨c.base, c.walk, D.isCycle_walk c hc, hmem⟩

/-- Every arrow of a finite arrow family whose in-degrees and out-degrees agree at every vertex
lies on a directed cycle. -/
theorem ArrowWalk.liesOnCycle_of_forall_inDegree_eq_outDegree
    (hbal : ∀ v, inDegree Q v = outDegree Q v) {x y : V} (e : Q x y) : LiesOnCycle e := by
  -- The constant assignment `1` is a nonnegative circulation, positive on every arrow.
  have hf : IsCirculation (fun (_ _ : V) (_ : Q _ _) ↦ (1 : ℤ)) :=
    (isCirculation_iff _).2 fun v ↦ by rw [excessAt_const, hbal v, sub_self]
  exact hf.liesOnCycle_of_pos (fun _ _ _ ↦ zero_le_one) e one_pos

/-- In a finite arrow family whose in-degrees and out-degrees agree at every vertex, a directed
walk joins `x` to `y` exactly when a zigzag of arrows, each traversed in either direction,
joins them. -/
theorem nonempty_arrowWalk_iff_reflTransGen_of_forall_inDegree_eq_outDegree
    (hbal : ∀ v, inDegree Q v = outDegree Q v) {x y : V} :
    Nonempty (ArrowWalk Q x y) ↔
      ReflTransGen (fun u v ↦ Nonempty (Q u v) ∨ Nonempty (Q v u)) x y := by
  refine ⟨fun h ↦ ReflTransGen.mono (fun _ _ ↦ Or.inl) _ _
    ((@_root_.Quiver.reachable_iff_reflTransGen V ⟨Q⟩ x y).1 h), fun h ↦ ?_⟩
  induction h with
  | refl => exact ⟨ArrowWalk.nil x⟩
  | tail _ huv ih =>
    obtain ⟨p⟩ := ih
    rcases huv with he | he
    · obtain ⟨e⟩ := he
      exact ⟨p.cons e⟩
    · obtain ⟨e⟩ := he
      -- An arrow backwards lies on a directed cycle, whose rest returns along it.
      obtain ⟨q⟩ := (ArrowWalk.liesOnCycle_iff_nonempty e).1
        (ArrowWalk.liesOnCycle_of_forall_inDegree_eq_outDegree hbal e)
      exact ⟨p.comp q⟩

/-- A finite arrow family whose in-degrees and out-degrees agree at every vertex is strongly
connected exactly when it is weakly connected, that is, when any two vertices are joined by a path
in the symmetrized quiver. -/
theorem isStronglyConnected_iff_of_forall_inDegree_eq_outDegree
    (hbal : ∀ v, inDegree Q v = outDegree Q v) :
    @Quiver.IsStronglyConnected V ⟨Q⟩ ↔
      @Quiver.IsStronglyConnected (Quiver.Symmetrify V) (@Quiver.symmetrifyQuiver V ⟨Q⟩) := by
  rw [isStronglyConnected_iff_isWeaklyConnected_and_forall_liesOnCycle]
  exact and_iff_left fun _ _ e ↦ ArrowWalk.liesOnCycle_of_forall_inDegree_eq_outDegree hbal e

end TauCeti
