/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
public import TauCeti.Combinatorics.PermutationTriple.ComputedInvariants
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Small combinatorial maps and their genus

Maps on `Fin n` are read through the identity numbering, whose triple is computed by kernel
evaluation: the single edge and the loop on two darts, two parallel edges (the digon), two disjoint
edges, two loops side by side (the figure eight), the map on the torus with one vertex and one
face, and a single edge beside that torus map, which has Euler characteristic `2` without being
planar. For the digon and the figure eight, the numbers of cells are also computed, and for the
figure eight the degrees of the faces. For the single edge, the face permutation and the degree of
the face are computed.
-/

public section

namespace TauCeti.Examples.SmallMaps

open Equiv TauCeti.CombinatorialMap

/-- Planarity of a map on `Fin n`, read off its triple through the identity numbering. -/
theorem isPlanar_iff_ofTwo {n : ℕ} (M : CombinatorialMap (Fin n)) :
    M.IsPlanar ↔ (PermutationTriple.ofTwo M.σ M.α).IsConnected ∧
      (PermutationTriple.ofTwo M.σ M.α).computedEulerChar = 2 := by
  rw [isPlanar_iff, ← isConnected_toPermutationTriple_iff M (Equiv.refl _),
    ← eulerChar_toPermutationTriple M (Equiv.refl _), toPermutationTriple_refl,
    PermutationTriple.computedEulerChar_eq]

/-! ### Maps on two darts -/

/-- The map on two darts with rotation `σ` and the swap as edge involution. -/
@[expose] def ofFinTwo (σ : Perm (Fin 2)) : CombinatorialMap (Fin 2) where
  σ := σ
  α := swap 0 1
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The single edge: two vertices and one face. -/
@[expose] def singleEdge : CombinatorialMap (Fin 2) := ofFinTwo 1

/-- The face permutation of the single edge exchanges its two darts. -/
theorem facePerm_singleEdge : singleEdge.facePerm = swap 0 1 := by
  ext d
  simp [facePerm_def, singleEdge, ofFinTwo]

/-- Both darts of the single edge lie in a face of degree `2`. -/
theorem faceDegree_singleEdge (d : Fin 2) : singleEdge.faceDegree d = 2 := by
  rw [faceDegree_def, facePerm_singleEdge]
  exact singleEdge.isPerfectMatching_α.minimalPeriod_eq_two d

/-- The loop: one vertex and two faces. -/
@[expose] def loop : CombinatorialMap (Fin 2) := ofFinTwo (swap 0 1)

/-- The rotation of the loop exchanges its two darts. -/
theorem loop_σ : loop.σ = swap 0 1 := (rfl)

/-- The edge involution of the loop exchanges its two darts. -/
theorem loop_α : loop.α = swap 0 1 := (rfl)

/-- The single edge is planar. -/
theorem isPlanar_singleEdge : singleEdge.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

/-- The loop is planar. -/
theorem isPlanar_loop : loop.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

/-! ### Maps on four darts -/

/-- The map on four darts with rotation `σ` and edge involution `(0 1)(2 3)`. -/
@[expose] def ofFinFour (σ : Perm (Fin 4)) : CombinatorialMap (Fin 4) where
  σ := σ
  α := swap 0 1 * swap 2 3
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The digon: two parallel edges `{0, 1}` and `{2, 3}` between two vertices, that of the darts `0`
and `2` and that of the darts `1` and `3`. -/
@[expose] def digon : CombinatorialMap (Fin 4) := ofFinFour (swap 0 2 * swap 1 3)

/-- The digon is planar. -/
theorem isPlanar_digon : digon.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

/-- The digon has two vertices, two edges and two faces. -/
theorem cellCounts_digon :
    (digon.vertexCount, digon.edgeCount, digon.faceCount) = (2, 2, 2) := by
  rw [← cycleCounts_toPermutationTriple digon (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedCycleCounts_eq]
  decide +kernel

/-- Two disjoint edges `{0, 1}` and `{2, 3}`, with four vertices. -/
@[expose] def twoEdges : CombinatorialMap (Fin 4) := ofFinFour 1

/-- Two disjoint edges have Euler characteristic `4`. -/
theorem eulerChar_twoEdges : twoEdges.eulerChar = 4 := by
  rw [← eulerChar_toPermutationTriple _ (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedEulerChar_eq]
  decide +kernel

/-- Two disjoint edges do not form a connected map. -/
theorem not_isConnected_twoEdges : ¬ twoEdges.IsConnected := by
  rw [← isConnected_toPermutationTriple_iff _ (Equiv.refl _), toPermutationTriple_refl]
  decide +kernel

/-- The figure eight: two loops side by side at one vertex, with rotation `(0 1 2 3)`. -/
@[expose] def figureEight : CombinatorialMap (Fin 4) := ofFinFour (finRotate 4)

/-- The rotation of the figure eight is `(0 1 2 3)`. -/
theorem figureEight_σ : figureEight.σ = finRotate 4 := (rfl)

/-- The edge involution of the figure eight is `(0 1)(2 3)`. -/
theorem figureEight_α : figureEight.α = swap 0 1 * swap 2 3 := (rfl)

/-- The figure eight is planar. -/
theorem isPlanar_figureEight : figureEight.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

/-- The figure eight has one vertex, two edges and three faces. -/
theorem cellCounts_figureEight :
    (figureEight.vertexCount, figureEight.edgeCount, figureEight.faceCount) = (1, 2, 3) := by
  rw [← cycleCounts_toPermutationTriple figureEight (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedCycleCounts_eq]
  decide +kernel

/-- The darts `0` and `2` of the figure eight lie in a face of degree `2`, the outer face, and the
darts `1` and `3` in faces of degree `1`. -/
theorem faceDegree_figureEight (d : Fin 4) :
    figureEight.faceDegree d = if d = 0 ∨ d = 2 then 2 else 1 := by
  rw [faceDegree_def, facePerm_def, ← Perm.cycleLenOf_eq_minimalPeriod]
  revert d
  decide +kernel

/-- The map on the torus with one vertex, two edges and one face, with rotation `(0 2 1 3)`. -/
def torus : CombinatorialMap (Fin 4) := ofFinFour (swap 0 2 * swap 2 1 * swap 1 3)

/-- The rotation of the torus map is `(0 2 1 3)`. -/
theorem torus_σ : torus.σ = swap 0 2 * swap 2 1 * swap 1 3 := (rfl)

/-- The edge involution of the torus map is `(0 1)(2 3)`. -/
theorem torus_α : torus.α = swap 0 1 * swap 2 3 := (rfl)

/-- The torus map is connected. -/
theorem isConnected_torus : torus.IsConnected := by
  rw [← isConnected_toPermutationTriple_iff _ (Equiv.refl _), toPermutationTriple_refl]
  decide +kernel

/-- The torus map has genus `1`. -/
theorem genus_torus : torus.genus = 1 := by
  rw [← genus_toPermutationTriple _ (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedGenus_eq]
  decide +kernel

/-! ### A disconnected map of Euler characteristic `2` -/

/-- A single edge on the darts `0`, `1` beside the torus map with rotation `(2 4 3 5)` on the darts
`2`, `3`, `4`, `5`. -/
def edgeAndTorus : CombinatorialMap (Fin 6) where
  σ := swap 2 4 * swap 4 3 * swap 3 5
  α := swap 0 1 * swap 2 3 * swap 4 5
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The single edge beside the torus map has Euler characteristic `2 + 0`. -/
theorem eulerChar_edgeAndTorus : edgeAndTorus.eulerChar = 2 := by
  rw [← eulerChar_toPermutationTriple _ (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedEulerChar_eq]
  decide +kernel

/-- The single edge beside the torus map is not planar. -/
theorem not_isPlanar_edgeAndTorus : ¬ edgeAndTorus.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

end TauCeti.Examples.SmallMaps
