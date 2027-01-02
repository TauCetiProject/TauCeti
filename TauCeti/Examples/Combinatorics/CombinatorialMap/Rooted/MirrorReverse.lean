/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.MirrorReverse
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps
import TauCeti.Examples.Combinatorics.CombinatorialMap.Connectivity

/-!
# Examples of the mirror image followed by root reversal

The map `digonWithPendantEdge` has two parallel edges between the vertices `W` and `v` and a pendant
edge between `v` and a third vertex. It is planar and bipartite, with a face of degree `2` and a
face of degree `4`. Root it at a dart from `W` to `v` in the face of degree `4`, and point it at
`v`.

* The root dart ends at the marked vertex, so the root sign is `false`.
* The mirror image with the same root still has root sign `false`, and its root face has degree `2`.
* After the mirror image followed by root reversal, the root sign is `true` and the root face has
  degree `4` again.

The exchange of the root signs can fail if the map is not connected or not bipartite. For the loop,
which is not bipartite, and for two disjoint edges pointed at the edge that does not contain the
root, the root sign is `false` both before and after the operation.
-/

open Equiv

public section

namespace TauCeti.Examples.MirrorReverse

open TauCeti.CombinatorialMap PointedRootedClass SmallMaps MapConnectivity

/-- The map with edges `{0, 1}`, `{2, 3}` and `{4, 5}` and with three vertices: that of the darts
`0, 2`, that of the dart `4` and that of the darts `1, 5, 3`, in this cyclic order. -/
def digonWithPendantEdge : CombinatorialMap (Fin 6) where
  σ := swap 0 2 * (swap 1 5 * swap 5 3)
  α := swap 0 1 * swap 2 3 * swap 4 5
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The edge involution exchanges `0` and `1`. -/
theorem digonWithPendantEdge_α_zero : digonWithPendantEdge.α 0 = 1 := by
  rw [digonWithPendantEdge]
  decide

/-- The map is planar. -/
theorem isPlanar_digonWithPendantEdge : digonWithPendantEdge.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

/-- The map is bipartite: the vertex of the odd darts has one colour and the other two vertices have
the other colour. -/
theorem isBipartite_digonWithPendantEdge : digonWithPendantEdge.IsBipartite := by
  rw [isBipartite_iff_exists_dart_coloring, digonWithPendantEdge]
  exact ⟨fun d ↦ decide (d.val % 2 = 0), by decide, by decide⟩

/-- The darts `1` and `2` lie in a face of degree `2` and the other darts in a face of degree
`4`. -/
theorem faceDegree_digonWithPendantEdge (d : Fin 6) :
    digonWithPendantEdge.faceDegree d = if d = 1 ∨ d = 2 then 2 else 4 := by
  rw [faceDegree_def, facePerm_def, ← Perm.cycleLenOf_eq_minimalPeriod]
  revert d
  decide +kernel

/-- The pointed rooted classes of planar bipartite maps on six darts, rooted at the dart `0`. -/
abbrev PointedBipartite : Type :=
  PointedRootedClass (fun M : CombinatorialMap (Fin 6) ↦ M.IsPlanar ∧ M.IsBipartite) 0

/-- The map `digonWithPendantEdge`, rooted at the dart `0` and pointed at the vertex of the dart
`1`. -/
def pointedDigon : PointedBipartite :=
  mk 0 ⟨digonWithPendantEdge, isPlanar_digonWithPendantEdge, isBipartite_digonWithPendantEdge⟩ 1

/-- The root dart of `pointedDigon` ends at the marked vertex, so the root sign is `false`. -/
theorem rootSign_pointedDigon : pointedDigon.rootSign = false := by
  simp [pointedDigon, digonWithPendantEdge_α_zero]

-- The root face has degree `4`.
example : pointedDigon.forget.rootFaceDegree = 4 := by
  simp [pointedDigon, faceDegree_digonWithPendantEdge]

-- The mirror image with the same root has the same root sign, but its root face has degree `2`.
example :
    let c : PointedBipartite := mk 0 ⟨digonWithPendantEdge.mirror, by
      simp [isPlanar_digonWithPendantEdge, isBipartite_digonWithPendantEdge]⟩ 1
    c.rootSign = false ∧ c.forget.rootFaceDegree = 2 := by
  simp [digonWithPendantEdge_α_zero, faceDegree_digonWithPendantEdge]

-- With the root reversed as well, the root sign changes and the root face has degree `4`.
example : (pointedDigon.mirrorReverse (by simp)).rootSign = true ∧
    (pointedDigon.mirrorReverse (by simp)).forget.rootFaceDegree = 4 := by
  rw [rootSign_mirrorReverse _ (fun _ hM ↦ hM.1.isConnected) fun _ hM ↦ hM.2,
    rootSign_pointedDigon]
  simp [pointedDigon, faceDegree_digonWithPendantEdge]

-- The reversed root can be moved back to the root by the transposition of the two darts.
example (M : {M : CombinatorialMap (Fin 6) // M.IsPlanar ∧ M.IsBipartite}) (p : Fin 6) :
    (mk 0 M p).mirrorReverse (by simp) =
      mk 0 ⟨M.val.mirror.transport (swap 0 (M.val.α 0)), by simpa using M.property⟩
        (swap 0 (M.val.α 0) p) :=
  mirrorReverse_mk_eq _ M p (swap_apply_right _ _) _

-- The loop has one vertex and is not bipartite: both root signs are `false`.
example (p : Fin 2) :
    let c : PointedRootedClass (fun _ ↦ True) (0 : Fin 2) := mk 0 ⟨loop, trivial⟩ p
    c.rootSign = false ∧ (c.mirrorReverse fun _ _ ↦ trivial).rootSign = false := by
  have h : loop.vertexOf (loop.α 0) = loop.vertexOf 0 := by
    rw [loop_α, ← loop_σ, vertexOf_σ]
  simp [h]

-- Two disjoint edges form a bipartite map that is not connected. If the marked vertex is not on the
-- edge of the root, both root signs are `false`.
example :
    let c : PointedRootedClass (fun _ ↦ True) (0 : Fin 4) := mk 0 ⟨twoEdges, trivial⟩ 2
    c.rootSign = false ∧ (c.mirrorReverse fun _ _ ↦ trivial).rootSign = false := by
  have h₀ : twoEdges.graph.dist (twoEdges.vertexOf 0) (twoEdges.vertexOf 2) = 0 :=
    SimpleGraph.dist_eq_zero_of_not_reachable (not_reachable_twoEdges le_rfl)
  have h₁ : twoEdges.graph.dist (twoEdges.vertexOf (twoEdges.α 0)) (twoEdges.vertexOf 2) = 0 :=
    SimpleGraph.dist_eq_zero_of_not_reachable fun h ↦
      not_reachable_twoEdges le_rfl ((twoEdges.reachable_vertexOf_α 0).trans h)
  simp [h₀, h₁]

end TauCeti.Examples.MirrorReverse
