/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Induced balls in simple graphs

The graph induced on a ball retains distances to its centre. Consequently its concentric
smaller balls are canonically isomorphic to the corresponding balls in the original graph.
This lets us restrict a rooted isomorphism to any smaller radius, including when we start
with an isomorphism of whole components (radius `⊤`).
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x : V} {y : W} {r s : ℕ∞}

/-- Every vertex in the component of `x` appears at a finite radius. -/
theorem iUnion_ball_natCast_add_one (G : SimpleGraph V) (x : V) :
    (⋃ n : ℕ, G.ball x (n + 1)) = (G.connectedComponentMk x).supp := by
  rw [← ball_top]
  refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ ball_mono le_top) fun v hv ↦ ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (mem_ball.mp hv).ne
  exact Set.mem_iUnion.mpr ⟨n, by simp [← hn, ENat.lt_natCast_add_one_iff]⟩

/-- Inducing on a ball preserves the extended distance to the centre. -/
@[simp]
theorem edist_induce_ball {hx : x ∈ G.ball x r} (v : G.ball x r) :
    (G.induce (G.ball x r)).edist v ⟨x, hx⟩ = G.edist v.val x := by
  classical
  have hv := mem_ball.mp v.property
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hv.ne_top
  have hsub : ∀ w ∈ p.support, w ∈ G.ball x r := by
    intro w hw
    refine mem_ball.mpr ((p.dropUntil w hw).edist_le.trans_lt ?_)
    exact (Nat.cast_le.mpr (p.length_dropUntil_le_length hw)).trans_lt (hp.trans_lt hv)
  refine le_antisymm ?_ ((Embedding.induce _).toHom.edist_le v ⟨x, hx⟩)
  exact (p.induce _ hsub).edist_le.trans_eq (by rw [Walk.length_induce, hp])

/-- The induced graph of a positive-radius ball is connected. -/
theorem connected_induce_ball (G : SimpleGraph V) (x : V) (hr : 0 < r) :
    (G.induce (G.ball x r)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, mem_ball_self hr⟩, fun v ↦ ?_⟩
  apply Reachable.symm
  rw [← edist_ne_top_iff_reachable, edist_induce_ball]
  exact (mem_ball.mp v.property).ne_top

/-- The isomorphism from a concentric ball in an induced ball to the original smaller ball
forgets the intermediate subtype. -/
def induceBallIso (G : SimpleGraph V) (x : V) (hr : 0 < r) (hs : s ≤ r) :
    (G.induce (G.ball x r)).induce
      ((G.induce (G.ball x r)).ball ⟨x, mem_ball_self hr⟩ s) ≃g G.induce (G.ball x s) where
  toEquiv := (Equiv.subtypeEquivRight (q := fun v : G.ball x r ↦ v.val ∈ G.ball x s)
    fun v ↦ by rw [mem_ball, edist_induce_ball, mem_ball]).trans
      (Equiv.subtypeSubtypeEquivSubtype fun {_} hv ↦ ball_mono hs hv)
  map_rel_iff' := by
    -- Both induced adjacencies are the ambient adjacency on the underlying vertices.
    intro v w
    exact Iff.rfl

/-- The underlying vertex of the flattened ball. -/
@[simp]
theorem induceBallIso_apply_val (hr : 0 < r) (hs : s ≤ r) (v) :
    (G.induceBallIso x hr hs v).val = v.val.val :=
  (rfl)

/-- The inverse inserts the intermediate ball membership without changing the vertex. -/
@[simp]
theorem induceBallIso_symm_apply_val (hr : 0 < r) (hs : s ≤ r) (v) :
    ((G.induceBallIso x hr hs).symm v).val = Set.inclusion (ball_mono hs) v :=
  (rfl)

/-- An isomorphism maps each ball bijectively onto the ball about the image centre. -/
theorem Iso.bijOn_ball (e : G ≃g H) (x : V) (r : ℕ∞) :
    Set.BijOn e (G.ball x r) (H.ball (e x) r) := by
  have h : G.ball x r = e ⁻¹' H.ball (e x) r := by ext; simp [e.edist_eq]
  rw [h]
  exact e.bijective.bijOn_preimage

namespace Iso

variable (e : G.induce (G.ball x r) ≃g H.induce (H.ball y r))
  (hr : 0 < r) (he : e ⟨x, mem_ball_self hr⟩ = ⟨y, mem_ball_self hr⟩) (hs : s ≤ r)

/-- Restrict an isomorphism of balls matching their centres to a smaller radius. -/
def restrictBall : G.induce (G.ball x s) ≃g H.induce (H.ball y s) :=
  (G.induceBallIso x hr hs).symm.trans <|
    (e.induce (he ▸ e.bijOn_ball ⟨x, mem_ball_self hr⟩ s)).trans (H.induceBallIso y hr hs)

/-- Restriction agrees with the original isomorphism on underlying vertices. -/
@[simp]
theorem restrictBall_apply_val (v : G.ball x s) :
    (e.restrictBall hr he hs v).val = (e (Set.inclusion (ball_mono hs) v)).val :=
  (rfl)

/-- The inverse restriction agrees with the inverse of the original isomorphism. -/
@[simp]
theorem restrictBall_symm_apply_val (w : H.ball y s) :
    ((e.restrictBall hr he hs).symm w).val = (e.symm (Set.inclusion (ball_mono hs) w)).val :=
  (rfl)

end Iso

end SimpleGraph
