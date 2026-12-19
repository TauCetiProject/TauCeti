/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Augmentation
public import TauCeti.Combinatorics.Network.VertexSplitting.Basic

/-!
# Traffic carried by walks in a split network

Projection preserves the traffic on each original arrow, including repeated traversals.
For walks without repeated arrows, the traffic on a nonterminal split arrow instead measures
how many projected walks visit the vertex. These identities transfer path packings to flows
and recover vertex usage from a flow decomposition.
-/

public section

namespace TauCeti

open Finset SplitHom

universe u v

variable {V : Type u} {Q : V → V → Type v} {K : Type*}

/-- Restricting traffic on one split-network arrow gives the traffic on the walk it traces
in the original network. -/
@[simp]
theorem SplitHom.originalAssignment_single [AddMonoid K] {x y : V × Bool}
    (e : SplitHom Q x y) (w : K) :
    originalAssignment (Assignment.single e w) = walkAssignment e.toWalk w := by
  classical
  cases e using SplitHom.induction_on
  · rw [toWalk_original, walkAssignment_cons, walkAssignment_nil, zero_add]
    ext i j f
    simp only [originalAssignment_apply, Assignment.single_apply, mk_original_inj]
  · rw [toWalk_split, walkAssignment_nil]
    ext i j f
    simp [Assignment.single_apply]

/-- Restricting the assignment of a split walk to the original arrows gives the assignment
of the projected walk. -/
@[simp]
theorem SplitHom.originalAssignment_walkAssignment [AddMonoid K] {x y : V × Bool}
    (p : ArrowWalk (SplitHom Q) x y) (w : K) :
    originalAssignment (walkAssignment p w) = walkAssignment p.splitProj w := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [walkAssignment_cons, originalAssignment_add, ih, originalAssignment_single,
      ArrowWalk.splitProj_cons, walkAssignment_comp]

variable {ι : Type*} [Fintype ι] [AddCommMonoid K] {s t : V}
  {P : ι → ArrowWalk (SplitHom Q) (s, true) (t, false)}

/-- An indexed family may repeat walks, but each walk must have no repeated arrows.
Traffic through a nonterminal split arrow is the common weight times the number of indices
whose projected walk visits that vertex. -/
theorem sum_walkAssignment_split [DecidableEq V] (hP : ∀ i, (P i).arrows.Nodup) (w : K)
    {v : V} (hvs : v ≠ s) (hvt : v ≠ t) :
    (∑ i, walkAssignment (P i) w) (split v) =
      #{i | v ∈ (P i).splitProj.vertices} • w := by
  simp only [Fintype.sum_apply, ← sum_const, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := ArrowWalk.split_mem_arrows_iff_mem_vertices_splitProj (q := P i) hvs hvt
  split_ifs with hv
  · exact walkAssignment_eq_of_mem (hP i) w (h.2 hv)
  · exact walkAssignment_eq_zero_of_notMem _ w (mt h.1 hv)

end TauCeti
