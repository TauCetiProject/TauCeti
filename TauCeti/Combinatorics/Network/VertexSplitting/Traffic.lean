/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Augmentation
public import TauCeti.Combinatorics.Network.VertexSplitting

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

/-- Restricting the assignment of a split walk to the original arrows gives the assignment
of the projected walk. -/
@[simp]
theorem SplitHom.originalAssignment_walkAssignment [AddMonoid K] {x y : V × Bool}
    (p : ArrowWalk (SplitHom Q) x y) (w : K) :
    originalAssignment (walkAssignment p w) = walkAssignment p.splitProj w := by
  classical
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    rw [walkAssignment_cons, originalAssignment_add, ih, ArrowWalk.splitProj_cons,
      walkAssignment_comp]
    congr 1
    rcases y with ⟨a, _ | _⟩ <;> rcases z with ⟨b, _ | _⟩
    · exact e.elim
    · obtain rfl : a = b := e.property
      rw [eq_split e, toWalk_split, walkAssignment_nil]
      ext i j f
      simp [Assignment.single_apply]
    · obtain ⟨e, rfl⟩ := exists_original e
      rw [toWalk_original, walkAssignment_cons, walkAssignment_nil, zero_add]
      ext i j f
      rw [originalAssignment_apply, Assignment.single_apply, Assignment.single_apply]
      congr 1
      apply propext
      constructor
      · intro h
        have he := congrArg (fun a ↦ (toWalk a.2.2).arrows) h
        simpa only [toWalk_original, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
          List.nil_append, List.singleton_inj] using he
      · intro h
        cases h
        rfl
    · exact e.elim

variable {ι : Type*} [Fintype ι] [AddCommMonoid K] {s t : V}
  {P : ι → ArrowWalk (SplitHom Q) (s, true) (t, false)}

/-- Traffic through a nonterminal split arrow counts the members visiting that vertex,
with repetitions and a common weight. -/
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
