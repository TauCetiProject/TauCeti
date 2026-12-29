/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.Girth

/-!
# Induced balls in simple graphs

The graph induced on a ball retains distances to its centre. Consequently its concentric
smaller balls are canonically isomorphic to the corresponding balls in the original graph.
This lets us restrict a rooted isomorphism to any smaller radius, including when we start
with an isomorphism of whole components (radius `⊤`).

If the vertices within distance `r` of `x` do not induce an acyclic graph, then one of them lies on
a cycle of length at most `2r + 1`
(`SimpleGraph.exists_isCycle_length_le_of_not_isAcyclic_induce_ball`). Hence a graph looks like a
tree near every vertex that is far from all short cycles.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x : V} {y : W} {r s : ℕ∞}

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

/-- If the vertices within distance `r` of `x` do not induce an acyclic graph, then one of them lies
on a cycle of `G` of length at most `2r + 1`. -/
theorem exists_isCycle_length_le_of_not_isAcyclic_induce_ball {r : ℕ}
    (h : ¬(G.induce (G.ball x (r + 1))).IsAcyclic) :
    ∃ w ∈ G.ball x (r + 1), ∃ c : G.Walk w w, c.IsCycle ∧ c.length ≤ 2 * r + 1 := by
  have hx : x ∈ G.ball x (r + 1) := mem_ball_self (by simp)
  have hconn := G.connected_induce_ball x (r := r + 1) (by simp)
  -- The girth of the ball is at most `2 d + 1`, with `d ≤ r` the distance from `x` to some `y`.
  obtain ⟨y, hy⟩ := hconn.preconnected.exists_egirth_le_two_mul_dist_add_one h ⟨x, hx⟩
  have hyr : (G.induce (G.ball x (r + 1))).dist ⟨x, hx⟩ y ≤ r := by
    rw [← ENat.natCast_le_natCast, (hconn _ _).coe_dist_eq_edist, edist_comm, edist_induce_ball,
      ← ENat.lt_natCast_add_one_iff]
    exact y.property
  obtain ⟨w, c, hc, hlen⟩ := exists_egirth_eq_length.2 h
  refine ⟨_, w.property, c.map (Embedding.induce _).toHom, hc.map Subtype.val_injective, ?_⟩
  refine (c.length_map _).trans_le ?_
  have : c.length ≤ 2 * (G.induce (G.ball x (r + 1))).dist ⟨x, hx⟩ y + 1 := by
    exact_mod_cast hlen ▸ hy
  omega

/-- The isomorphism from a concentric ball in an induced ball to the original smaller ball
forgets the intermediate subtype. -/
def induceBallIso (G : SimpleGraph V) (x : V) (hr : 0 < r) (hs : s ≤ r) :
    (G.induce (G.ball x r)).induce
      ((G.induce (G.ball x r)).ball ⟨x, mem_ball_self hr⟩ s) ≃g G.induce (G.ball x s) :=
  let e : ((G.induce (G.ball x r)).ball ⟨x, mem_ball_self hr⟩ s) ≃ G.ball x s :=
    (Equiv.subtypeEquivRight (q := fun v : G.ball x r ↦ v.val ∈ G.ball x s)
      fun v ↦ by rw [mem_ball, edist_induce_ball, mem_ball]).trans
        (Equiv.subtypeSubtypeEquivSubtype fun {_} hv ↦ ball_mono hs hv)
  Iso.comap e (G.induce (G.ball x s))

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

/-- Restriction to a positive radius still matches the centres of the balls. -/
@[simp]
theorem restrictBall_apply_center {hx : x ∈ G.ball x s} :
    e.restrictBall hr he hs ⟨x, hx⟩ = ⟨y, mem_ball_self (by simpa using hx)⟩ := by
  apply Subtype.ext
  rw [restrictBall_apply_val]
  exact congrArg Subtype.val he

/-- The inverse restriction agrees with the inverse of the original isomorphism. -/
@[simp]
theorem restrictBall_symm_apply_val (w : H.ball y s) :
    ((e.restrictBall hr he hs).symm w).val = (e.symm (Set.inclusion (ball_mono hs) w)).val :=
  (rfl)

end Iso

end SimpleGraph
