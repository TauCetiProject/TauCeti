/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Small combinatorial maps and their genus

Maps on `Fin n` are read through the identity numbering, whose triple is computed by kernel
evaluation: the single edge and the loop on two darts, two loops side by side (the figure eight),
the map on the torus with one vertex and one face, and a single edge beside that torus map, which
has Euler characteristic `2` without being planar.
-/

public section

namespace TauCeti.Examples.SmallMaps

open Equiv TauCeti.CombinatorialMap

/-! ### Maps on two darts -/

/-- The map on two darts with rotation `σ` and the swap as edge involution. -/
private def ofFinTwo (σ : Perm (Fin 2)) : CombinatorialMap (Fin 2) where
  σ := σ
  α := swap 0 1
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

-- The single edge, with rotation `1`, is planar.
example : (ofFinTwo 1).IsPlanar := by
  rw [isPlanar_iff_isConnected_ofTwo_and_computedEulerChar_eq_two]
  decide +kernel

/-- The loop: one vertex and one edge on the sphere. -/
def loop : CombinatorialMap (Fin 2) := ofFinTwo (swap 0 1)

/-- The rotation of the loop exchanges its two darts. -/
@[simp]
theorem loop_σ : loop.σ = swap 0 1 := (rfl)

/-- The edge involution of the loop exchanges its two darts. -/
@[simp]
theorem loop_α : loop.α = swap 0 1 := (rfl)

/-- The loop is planar. -/
theorem isPlanar_loop : loop.IsPlanar := by
  rw [isPlanar_iff_isConnected_ofTwo_and_computedEulerChar_eq_two]
  decide +kernel

/-! ### Maps on four darts -/

/-- The map on four darts with rotation `σ` and edge involution `(0 1)(2 3)`. -/
private def ofFinFour (σ : Perm (Fin 4)) : CombinatorialMap (Fin 4) where
  σ := σ
  α := swap 0 1 * swap 2 3
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

-- The figure eight, with rotation `(0 1 2 3)`: one vertex, two edges, three faces.
example : (ofFinFour (finRotate 4)).IsPlanar := by
  rw [isPlanar_iff_isConnected_ofTwo_and_computedEulerChar_eq_two]
  decide +kernel

/-- The map on the torus with one vertex, two edges and one face. -/
def torus : CombinatorialMap (Fin 4) := ofFinFour (swap 0 2 * swap 2 1 * swap 1 3)

/-- The rotation of the torus map is `(0 2 1 3)`. -/
@[simp]
theorem torus_σ : torus.σ = swap 0 2 * swap 2 1 * swap 1 3 := (rfl)

/-- The edge involution of the torus map is `(0 1)(2 3)`. -/
@[simp]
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
private def edgeAndTorus : CombinatorialMap (Fin 6) where
  σ := swap 2 4 * swap 4 3 * swap 3 5
  α := swap 0 1 * swap 2 3 * swap 4 5
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

-- The single edge beside the torus map has `χ = 2 + 0` but is not planar.
example : edgeAndTorus.eulerChar = 2 ∧ ¬ edgeAndTorus.IsPlanar := by
  rw [isPlanar_iff_isConnected_ofTwo_and_computedEulerChar_eq_two,
    ← eulerChar_toPermutationTriple _ (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedEulerChar_eq]
  decide +kernel

end TauCeti.Examples.SmallMaps
