/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.TwoTypeWeight

/-!
# Examples of two-type weights of plane trees

Two-type weights of small trees, the same weights read on the Janson–Stefánsson trees, and a pair of
weights for which every finite tree has weight zero.
-/

public section

open scoped ENNReal

namespace TauCeti.Examples.TwoTypeWeight

open PlaneTree

variable {α : Type*} (w₀ w₁ : ℕ → ℝ≥0∞)

/-- A white root with two black children, of which only the second has a child: the root has the
weight `w₀ 2`, its children have the weights `w₁ 0` and `w₁ 1`, and the last vertex is white and has
no child. -/
example (w b₁ b₂ w' : α) :
    (node w [leaf b₁, node b₂ [leaf w']]).twoTypeWeight w₀ w₁ =
      w₀ 2 * (w₁ 0 * (w₁ 1 * w₀ 0)) := by simp

/-- For the geometric white weights `a * c ^ k`, the weight of this tree is the product weight of
its Janson–Stefánsson tree, which has vertices with `1` and `2` children and two leaves. -/
example (a c : ℝ≥0∞) (w b₁ b₂ w' : α) :
    (node w [leaf b₁, node b₂ [leaf w']]).twoTypeWeight (fun k ↦ a * c ^ k) w₁ =
      (node b₁ [node b₂ [leaf w', leaf w]]).weight fun k ↦ k.casesOn a fun j ↦ c * w₁ j := by
  refine (twoTypeWeight_geometric (w := fun k ↦ k.casesOn a fun j ↦ c * w₁ j) (fun _ ↦ rfl) _).trans
    (congrArg _ ?_)
  simp

/-- When both types have exactly one child, the product of the means is `1`, but every finite tree
has weight zero, since it has a leaf. So the two-type weights of all trees do not add up to `1`. -/
example (t : PlaneTree α) : t.twoTypeWeight (Pi.single 1 1) (Pi.single 1 1) = 0 := by
  rw [twoTypeWeight_self, weight_eq_zero_of_apply_zero_eq_zero (by simp)]

end TauCeti.Examples.TwoTypeWeight
