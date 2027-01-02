/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.ContractEdge
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Examples of the contraction of an edge

* Two vertices joined by three edges, with the same cyclic order of the edges at both ends, form a
  map on the torus with one face. Contracting an edge leaves one vertex with two loops, on the torus
  and with one face.
* The single edge is a component whose two ends have degree `1`. Contracting it leaves no vertex and
  no face.
* The path with two edges has an end of degree `1`. Contracting its edge leaves a single edge, in
  which the dart that remains at the middle vertex is alone.
-/

public section

namespace TauCeti.Examples.CombinatorialMap

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-! ### Three parallel edges on the torus -/

/-- Two vertices, `{0, 2, 4}` and `{1, 3, 5}`, joined by the edges `{0, 1}`, `{2, 3}` and `{4, 5}`,
with the same cyclic order of the edges at both ends. -/
def torusTheta : CombinatorialMap (Fin 6) where
  σ := finRotate 6 ^ 2
  α := swap 0 1 * swap 2 3 * swap 4 5
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The rotation of the three parallel edges is `(0 2 4)(1 3 5)`. -/
theorem torusTheta_σ : torusTheta.σ = finRotate 6 ^ 2 := (rfl)

/-- The edge involution of the three parallel edges is `(0 1)(2 3)(4 5)`. -/
theorem torusTheta_α : torusTheta.α = swap 0 1 * swap 2 3 * swap 4 5 := (rfl)

/-- The three parallel edges form a connected map. -/
theorem isConnected_torusTheta : torusTheta.IsConnected := by
  rw [← isConnected_toPermutationTriple_iff _ (Equiv.refl _), toPermutationTriple_refl]
  decide +kernel

/-- The three parallel edges form a map of genus `1`. -/
theorem genus_torusTheta : torusTheta.genus = 1 := by
  rw [← genus_toPermutationTriple _ (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedGenus_eq]
  decide +kernel

/-- The three parallel edges form a map with two vertices, three edges and one face. -/
theorem cellCounts_torusTheta :
    (torusTheta.vertexCount, torusTheta.edgeCount, torusTheta.faceCount) = (2, 3, 1) := by
  rw [← cycleCounts_toPermutationTriple torusTheta (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedCycleCounts_eq]
  decide +kernel

-- Contracting the edge `{0, 1}` leaves one vertex, two loops and one face on the torus.
example : (torusTheta.contractEdge 0).vertexCount = 1 ∧ (torusTheta.contractEdge 0).edgeCount = 2 ∧
    (torusTheta.contractEdge 0).faceCount = 1 ∧ (torusTheta.contractEdge 0).totalGenus = 1 := by
  have hc := cellCounts_torusTheta
  simp only [Prod.mk.injEq] at hc
  have hr : torusTheta.vertexOf 0 ≠ torusTheta.vertexOf (torusTheta.α 0) := by
    rw [Ne, vertexOf_eq_vertexOf_iff]
    decide +kernel
  have h : ¬ (torusTheta.σ 0 = 0 ∧ torusTheta.σ (torusTheta.α 0) = torusTheta.α 0) := by
    decide +kernel
  have hV := vertexCount_contractEdge_add_one hr h
  have hE := torusTheta.edgeCount_contractEdge_add_one 0
  exact ⟨by omega, by omega, (faceCount_contractEdge hr h).trans hc.2.2,
    (totalGenus_contractEdge hr).trans
      (isConnected_torusTheta.totalGenus_eq_genus.trans genus_torusTheta)⟩

/-! ### The single edge -/

-- Contracting the single edge, with two vertices and one face, leaves the empty map.
example : (singleEdge.contractEdge 0).vertexCount = 0 ∧
    (singleEdge.contractEdge 0).faceCount = 0 := by
  have hc : (singleEdge.vertexCount, singleEdge.edgeCount, singleEdge.faceCount) = (2, 1, 1) := by
    rw [← cycleCounts_toPermutationTriple singleEdge (Equiv.refl _), toPermutationTriple_refl,
      ← PermutationTriple.computedCycleCounts_eq]
    decide +kernel
  simp only [Prod.mk.injEq] at hc
  have h : singleEdge.σ 0 = 0 := by decide
  have h' : singleEdge.σ (singleEdge.α 0) = singleEdge.α 0 := by decide
  have hV := vertexCount_contractEdge_add_two_of_σ_eq h h'
  have hF := faceCount_contractEdge_add_one_of_σ_eq h h'
  omega

/-! ### The path with two edges -/

-- The path with edges `{0, 1}` and `{2, 3}` and middle vertex `{1, 2}`. The dart `0` is alone at
-- its vertex. Contracting its edge leaves the edge `{2, 3}`, and `2` is then alone at its vertex.
example (h : (2 : Fin 4) ∈ ({0, (ofFinFour (swap 1 2)).α 0}ᶜ : Set (Fin 4))) :
    (((ofFinFour (swap 1 2)).contractEdge 0).σ ⟨2, h⟩ : Fin 4) = 2 := by
  have h2 : (ofFinFour (swap 1 2)).σ 2 = (ofFinFour (swap 1 2)).α 0 := by decide
  rw [coe_contractEdge_σ_of_eq_α h2]
  decide

end TauCeti.Examples.CombinatorialMap
