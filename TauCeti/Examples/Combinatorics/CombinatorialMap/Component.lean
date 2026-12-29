/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Component
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps

/-!
# Examples of components of combinatorial maps

* Two disjoint edges have Euler characteristic `4 = 2 * 2`, and both components are planar.
* A single edge beside the torus map has Euler characteristic `2`, less than twice its number of
  components, so one of its components is not planar.
-/

public section

namespace TauCeti.Examples.CombinatorialMap

open TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-- Every dart of two disjoint edges lies in the component of `0` or in that of `2`. -/
theorem componentOf_twoEdges (d : Fin 4) : twoEdges.componentOf d = twoEdges.componentOf 0 ∨
    twoEdges.componentOf d = twoEdges.componentOf 2 := by
  have hd : d = 0 ∨ d = twoEdges.α 0 ∨ d = 2 ∨ d = twoEdges.α 2 := by
    revert d
    decide
  obtain rfl | rfl | rfl | rfl := hd <;> simp

-- The two edges are different components, and both are planar.
example : twoEdges.componentOf 0 ≠ twoEdges.componentOf 2 ∧
    ∀ c, (twoEdges.component c).IsPlanar := by
  constructor
  · exact fun h ↦ not_isConnected_twoEdges <| twoEdges.isConnected_iff_componentOf_eq.2
      ⟨inferInstance, by grind [componentOf_twoEdges]⟩
  · refine twoEdges.eulerChar_eq_two_mul_card_connectedComponent_iff.1 ?_
    have hle := twoEdges.eulerChar_le_two_mul_card_connectedComponent
    have hsurj : Function.Surjective ![twoEdges.componentOf 0, twoEdges.componentOf 2] := by
      intro c
      obtain ⟨d, rfl⟩ := twoEdges.componentOf_surjective c
      exact (componentOf_twoEdges d).elim (fun h ↦ ⟨0, h.symm⟩) fun h ↦ ⟨1, h.symm⟩
    have hcard := Nat.card_le_card_of_surjective _ hsurj
    rw [Nat.card_fin] at hcard
    rw [eulerChar_twoEdges] at hle ⊢
    omega

-- One of the two components of a single edge beside the torus map is not planar.
example : ¬ ∀ c, (edgeAndTorus.component c).IsPlanar := by
  rw [← eulerChar_eq_two_mul_card_connectedComponent_iff, eulerChar_edgeAndTorus]
  intro h
  refine not_isPlanar_edgeAndTorus ((isPlanar_iff _).2 ⟨?_, eulerChar_edgeAndTorus⟩)
  rw [isConnected_iff_card_connectedComponent_eq_one]
  omega

end TauCeti.Examples.CombinatorialMap
