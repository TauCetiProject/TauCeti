/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.MobileLabelling

/-!
# Examples of mobile labellings

A black vertex with `k` neighbours contributes the factor `(2 * k - 1).choose (k - 1)` to the number
of mobile labellings: `1`, `3` and `10` for `k = 1, 2, 3`. The labels around a black vertex are read
in cyclic order, and reversing this order with the labels fixed can violate the condition. For a
white root with a black leaf and a black vertex that has one white child, the labels of the
Janson–Stefánsson tree are computed from the walk around the mobile.
-/

public section

namespace TauCeti.Examples.MobileLabelling

open PlaneTree

/-- The tree with one vertex has one mobile labelling. -/
example : Nat.card {ℓ // (leaf ()).IsMobileLabelling ℓ} = 1 := by
  simp [natCard_mobileLabelling]

/-- The mobile with one edge, a white root and a black leaf, has one labelling. The condition that
labels vanish at black vertices is needed for this. -/
example : Nat.card {ℓ // (node () [leaf ()]).IsMobileLabelling ℓ} = 1 := by
  simp [natCard_mobileLabelling]

/-- A black vertex with two neighbours: `3` labellings. -/
example : Nat.card {ℓ // (node () [node () [leaf ()]]).IsMobileLabelling ℓ} = 3 := by
  simp [natCard_mobileLabelling]

/-- A black vertex with three neighbours: `10` labellings. -/
example : Nat.card {ℓ // (node () [node () [leaf (), leaf ()]]).IsMobileLabelling ℓ} = 10 := by
  simp [natCard_mobileLabelling, Nat.choose]

/-- The labels `0, 2, 1` around a black vertex, read from its parent, go down by at most `1` at each
step, also from `1` back to `0`. -/
example : (node () [node () [leaf (), leaf ()]]).IsMobileLabelling
    fun u ↦ if u = [1, 1] then 2 else if u = [1, 2] then 1 else 0 := by
  refine isMobileLabelling_iff.2 ⟨by simp, fun u hu hd ↦ ?_, fun u hu ↦ ?_⟩
  · -- The only black vertex is `[1]`.
    have hmem := append_singleton_mem_vertices_iff.2 ⟨le_rfl, hd⟩
    obtain rfl | rfl : u = [] ∨ u = [1] := by
      rcases u with _ | ⟨i, _ | ⟨j, v⟩⟩ <;> simp_all
    · simp at hu
    · simp only [degreeAt_node_succ_cons]
      refine ⟨by simp, fun j hj hj' ↦ ?_, by simp⟩
      obtain rfl : j = 1 := by simp at hj'; omega
      simp
  · have hne (v : List ℕ) (hv : v ∈ (node () [node () [leaf (), leaf ()]]).vertices)
        (hv' : Even v.length) : u ≠ v := by
      rintro rfl
      exact hu.elim (· hv) (Nat.not_odd_iff_even.2 hv')
    simp [hne [1, 1], hne [1, 2]]

/-- In the opposite order, the labels `0, 1, 2` go down by `2` from the last child to the parent. -/
example : ¬ (node () [node () [leaf (), leaf ()]]).IsMobileLabelling
    fun u ↦ if u = [1, 1] then 1 else if u = [1, 2] then 2 else 0 := fun h ↦ by
  simpa using h.apply_append_degreeAt_sub_one_le (u := [1]) (by simp)

/-- For the mobile with one edge, the walk is at the root at its two even steps, the first and the
last one. The two vertices of the Janson–Stefánsson tree have label `0`. -/
example (ℓ : {ℓ // (node () [leaf ()]).IsMobileLabelling ℓ}) :
    (node () [leaf ()]).jsWhite.vertices.map (mobileLabellingEquivBridgeLabelling _ ℓ).val =
      [0, 0] := by
  rw [map_vertices_mobileLabellingEquivBridgeLabelling]
  simp [List.range_succ, contourLabel_def, contourAddr_def, ℓ.property.apply_nil]

/-- A white root `W` with two black children, a leaf `B₁` and a vertex `B₂` with one white child
`w = [2, 1]`. The walk is at `W, W, w, W` at its even steps. In depth-first order, the vertices of
the Janson–Stefánsson tree are `B₁, B₂, w, W`, with labels `0, 0, ℓ w, 0`. -/
example (ℓ : {ℓ // (node () [leaf (), node () [leaf ()]]).IsMobileLabelling ℓ}) :
    (node () [leaf (), node () [leaf ()]]).jsWhite.vertices.map
      (mobileLabellingEquivBridgeLabelling _ ℓ).val = [0, 0, ℓ.val [2, 1], 0] := by
  rw [map_vertices_mobileLabellingEquivBridgeLabelling]
  simp [List.range_succ, contourLabel_def, contourAddr_def, ℓ.property.apply_nil]

end TauCeti.Examples.MobileLabelling
