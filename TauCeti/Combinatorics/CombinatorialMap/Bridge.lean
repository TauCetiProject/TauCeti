/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Combinatorics.CombinatorialMap.Dual
import Mathlib.Algebra.Field.ZMod
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# Bridges of a combinatorial map

An edge of a combinatorial map is a *bridge* of its multigraph (`Graph.IsBridge`) when it is an
edge cut by itself: for some set `S` of vertices, it is the only edge with one end in `S` and the
other end outside `S`. On a planar map, the edge of a dart `d` is a bridge exactly when `d` and
the opposite dart `α d` lie in the same face, that is, when the dual edge is a loop.

One direction holds on every surface. Going once around the face of `d`, the walk changes sides
of `S` only at the two darts `d` and `α d` of the bridge, and it changes sides an even number of
times since it returns to its start. As `d` lies on the face, so does `α d`. This needs finitely
many darts. On the infinite path, every edge is a bridge, but the darts going right form one face
and the darts going left another.

The converse needs planarity. On the torus, the map with one vertex, two loops and one face has
both dual edges loops, but no bridge, since a map with one vertex has no nonempty edge cut. On a
planar map, the function on the darts with value `1` at `d` and `α d` and `0` elsewhere, with
values in `ZMod 2`, is antisymmetric and sums to zero along every face when `d` and `α d` lie in
the same face. So it is the difference of a function on the vertices along each edge, by
`TauCeti.CombinatorialMap.IsPlanar.exists_vertex_potential_iff`, and the vertices where this
function is `1` separate the two ends of the edge of `d` and of no other edge.

## Main statements

* `TauCeti.CombinatorialMap.faceOf_α_eq_of_isBridge`: if the edge of `d` is a bridge, then `d` and
  `α d` lie in the same face.
* `TauCeti.CombinatorialMap.IsPlanar.isBridge_edgeOf_iff`: in a planar map, the edge of `d` is a
  bridge iff `d` and `α d` lie in the same face.
* `TauCeti.CombinatorialMap.IsPlanar.isBridge_edgeOf_iff_dual_isLoopAt`: in a planar map, an edge
  is a bridge iff its dual edge is a loop.
-/

open Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D}

/-- The edge of a dart `x` lies in the edge cut of a set `S` of vertices iff exactly one of the
ends of the edge lies in `S`. -/
theorem edgeOf_mem_edgeCut_iff {S : Set M.Vertex} {x : D} :
    M.edgeOf x ∈ M.multigraph.edgeCut S ↔
      (M.vertexOf x ∈ S ∧ M.vertexOf (M.α x) ∉ S) ∨ (M.vertexOf (M.α x) ∈ S ∧ M.vertexOf x ∉ S) :=
  (M.isLink_edgeOf x).mem_edgeCut_iff

open scoped Classical in
/-- Over the face of `x`, the Birkhoff sum of the function equal to `a` at `y` and to `0`
elsewhere is `a` if `y` lies in the face of `x`, and `0` otherwise. -/
private theorem birkhoffSum_facePerm_pi_single [Finite D] [DecidableEq D] {G : Type*}
    [AddCommMonoid G] (x y : D) (a : G) :
    birkhoffSum M.facePerm (Pi.single y a) (M.faceDegree x) x =
      if M.faceOf y = M.faceOf x then a else 0 := by
  have := Fintype.ofFinite D
  simp only [birkhoffSum, faceDegree_def, ← Equiv.Perm.coe_pow]
  rw [Equiv.Perm.sum_range_minimalPeriod, Finset.sum_pi_single']
  simp [faceOf_eq_faceOf_iff, Equiv.Perm.sameCycle_comm]

/-- **The two darts of a bridge lie in the same face.** If the edge of `d` is a bridge of the
multigraph of a map on finitely many darts, then `d` and `α d` lie in the same face: the dual edge
is a loop. The map need not be planar. -/
theorem faceOf_α_eq_of_isBridge [Finite D] {d : D} (h : M.multigraph.IsBridge (M.edgeOf d)) :
    M.faceOf (M.α d) = M.faceOf d := by
  classical
  obtain ⟨S, -, hS⟩ := h.isEdgeCut_singleton.exists_edgeCut
  -- The indicator `ψ` of the darts starting in `S` changes along the face permutation exactly at
  -- the two darts of the edge of `d`. Its changes along the face of `d` sum to `0`.
  let ψ : D → ZMod 2 := fun x ↦ if M.vertexOf x ∈ S then 1 else 0
  have hψ : ψ ∘ M.facePerm - ψ = Pi.single d 1 + Pi.single (M.α d) 1 := by
    funext x
    have hx : M.edgeOf x ∈ M.multigraph.edgeCut S ↔ x = d ∨ x = M.α d := by
      rw [hS, Set.mem_singleton_iff, eq_comm, edgeOf_eq_edgeOf_iff]
    rw [edgeOf_mem_edgeCut_iff] at hx
    have hd := M.α_free d
    simp only [ψ, Pi.sub_apply, Pi.add_apply, comp_apply, facePerm_apply, vertexOf_σ,
      Pi.single_apply]
    by_cases h₁ : M.vertexOf x ∈ S <;> by_cases h₂ : M.vertexOf (M.α x) ∈ S <;>
      by_cases h₃ : x = d <;> by_cases h₄ : x = M.α d <;> simp_all
  have hsum := birkhoffSum_comp_sub_self_apply M.facePerm ψ (M.faceDegree d) d
  rw [faceDegree_def, iterate_minimalPeriod, sub_self, hψ, birkhoffSum_add_apply, ← faceDegree_def,
    birkhoffSum_facePerm_pi_single, birkhoffSum_facePerm_pi_single, ite_eq_left rfl] at hsum
  by_contra hne
  rw [ite_eq_right hne, add_zero] at hsum
  exact one_ne_zero hsum

/-- **On a planar map, two darts of an edge in the same face make a bridge.** If `d` and `α d`
lie in the same face of a planar map, then the edge of `d` is a bridge of its multigraph. -/
theorem IsPlanar.isBridge_edgeOf_of_faceOf_α_eq [Finite D] (hM : M.IsPlanar) {d : D}
    (h : M.faceOf (M.α d) = M.faceOf d) : M.multigraph.IsBridge (M.edgeOf d) := by
  classical
  -- The function `w` equal to `1` at the two darts of the edge of `d` is a difference along each
  -- edge of a function `c` on the vertices, which separates exactly the ends of this edge.
  let w : D → ZMod 2 := Pi.single d 1 + Pi.single (M.α d) 1
  have hw : ∀ x, w (M.α x) = -w x := fun x ↦ by
    simp only [w, Pi.add_apply, Pi.single_apply, ZMod.neg_eq_self_mod_two,
      M.α_involutive.eq_iff, α_α, add_comm]
  have hface : ∀ x, birkhoffSum M.facePerm w (M.faceDegree x) x = 0 := fun x ↦ by
    rw [birkhoffSum_add_apply, birkhoffSum_facePerm_pi_single, birkhoffSum_facePerm_pi_single, h]
    split_ifs <;> decide
  obtain ⟨c, hc⟩ := hM.exists_vertex_potential_iff.2 ⟨hw, hface⟩
  refine Graph.isEdgeCut_iff.2 ⟨{v | c v = 1}, Set.ext fun e ↦ ?_⟩
  obtain ⟨x, rfl⟩ := M.edgeOf_surjective e
  have hsep (a b : ZMod 2) : ((a = 1 ∧ ¬b = 1) ∨ (b = 1 ∧ ¬a = 1)) ↔ a - b ≠ 0 := by
    revert a b; decide
  rw [edgeOf_mem_edgeCut_iff, Set.mem_singleton_iff, eq_comm, edgeOf_eq_edgeOf_iff]
  simp only [Set.mem_ofPred_eq, hsep, ← hc x, w, Pi.add_apply, Pi.single_apply]
  have hd := M.α_free d
  by_cases h₃ : x = d <;> by_cases h₄ : x = M.α d <;> simp_all

/-- **Bridges of a planar map.** In a planar map, the edge of `d` is a bridge of the multigraph iff
`d` and `α d` lie in the same face. -/
theorem IsPlanar.isBridge_edgeOf_iff [Finite D] (hM : M.IsPlanar) (d : D) :
    M.multigraph.IsBridge (M.edgeOf d) ↔ M.faceOf (M.α d) = M.faceOf d :=
  ⟨faceOf_α_eq_of_isBridge, hM.isBridge_edgeOf_of_faceOf_α_eq⟩

/-- **Bridges of a planar map and loops of its dual.** In a planar map, the edge of `d` is a
bridge of the multigraph iff the dual edge of `d` is a loop of the multigraph of the dual. -/
theorem IsPlanar.isBridge_edgeOf_iff_dual_isLoopAt [Finite D] (hM : M.IsPlanar) (d : D) :
    M.multigraph.IsBridge (M.edgeOf d) ↔
      M.dual.multigraph.IsLoopAt (M.dual.edgeOf d) (M.dual.vertexOf d) := by
  rw [isLoopAt_edgeOf_iff, dual_α, vertexOf_dual_eq_iff, hM.isBridge_edgeOf_iff]

end CombinatorialMap

end TauCeti
