/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Opening
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SuccessorClosure.Quadrangulation

/-!
# Examples of closures that are opened again

* The cherry, a root of label `0` with two children of label `-1`. In the opening of its closure,
  the face that contains the darts `(2, false)` and `(3, false)` gives the edge from the root to the
  second child, and the rotation at the root leads from the first child to the second one. In this
  face, the edge joins the vertex of maximal label to the vertex before it along the face.
* The map on the torus with one vertex and one face, with all labels `0`. Its closure is a
  quadrangulation of the torus, and the opening of this quadrangulation is the map again. So the
  planarity of the maps is not needed.
-/

public section

open Equiv Function Set

namespace TauCeti.Examples.SuccessorClosure

open CombinatorialMap ContourMap SmallMaps

/-- The opening of the closure of the cherry with labels `0` at the root and `-1` at the leaves: its
edge in the face of `(2, false)` has the darts `(2, false)` and `(3, false)`, and its rotation leads
from `(0, false)` to `(2, false)`. -/
example (h : Bijective (cherry.closureRotation ![0, -1, 0, -1] univ)) :
    let O := (cherry.closureMap ![0, -1, 0, -1] univ h).cvsOpening _
      (isQuadrangulation_closureMap h cherry_neg_label_σ abs_cherry_neg_label_α_sub_le_one)
      (closureLabel_closureMap_σ h cherry_neg_label_σ abs_cherry_neg_label_α_sub_le_one)
      (abs_closureLabel_closureMap_α_sub h)
    (O.α (cvsOpeningClosureMapEquiv h 2) : ↥(univ : Set (Fin (2 * 2))) × Bool) =
        (⟨3, mem_univ _⟩, false) ∧
      (O.σ (cvsOpeningClosureMapEquiv h 0) : ↥(univ : Set (Fin (2 * 2))) × Bool) =
        (⟨2, mem_univ _⟩, false) := by
  have h₂ : cherry.α 2 = 3 := by rw [cherry_α]; decide
  have h₀ : cherry.σ 0 = 2 := by rw [cherry_σ]; decide
  simp only [cvsOpening_closureMap h cherry_neg_label_σ abs_cherry_neg_label_α_sub_le_one,
    transport_α, transport_σ, permCongr_apply, symm_apply_apply, h₂, h₀,
    coe_cvsOpeningClosureMapEquiv_apply, and_self]

/-- The one-vertex map on the torus with all labels `0` is the opening of its closure, which is a
quadrangulation of the torus. -/
example (h : Bijective (torus.closureRotation (fun _ ↦ 0) univ)) :
    (torus.closureMap (fun _ ↦ 0) univ h).cvsOpening _
      (isQuadrangulation_closureMap h (fun _ ↦ rfl) (by simp))
      (closureLabel_closureMap_σ h (fun _ ↦ rfl) (by simp))
      (abs_closureLabel_closureMap_α_sub h) = torus.transport (cvsOpeningClosureMapEquiv h) :=
  cvsOpening_closureMap h (fun _ ↦ rfl) (by simp)

end TauCeti.Examples.SuccessorClosure
