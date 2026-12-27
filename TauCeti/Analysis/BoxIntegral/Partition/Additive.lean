/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoxIntegral.Partition.Additive

/-!
# Box-additive functions from biadditive functions

A function `B : ℝ →+ ℝ →+ M` that is additive in each variable gives a box-additive function of
boxes in the plane: its value at a box is the value of `B` at the two side lengths. For
multiplication this is the area.

* `BoxIntegral.BoxAdditiveMap.ofBiadditive`: the box-additive function defined by `B`.
* `BoxIntegral.BoxAdditiveMap.ofBiadditive_apply`: its value at a box.
-/

public section

noncomputable section

namespace BoxIntegral.BoxAdditiveMap

variable {M : Type*} [AddCommMonoid M]

/-- The box-additive function in the plane whose value at a box is the value of the biadditive
function `B` at the two side lengths of the box. -/
def ofBiadditive (B : ℝ →+ ℝ →+ M) : Fin 2 →ᵇᵃ M :=
  ofMapSplitAdd (fun J => B (J.upper 0 - J.lower 0) (J.upper 1 - J.lower 1)) ⊤ <| by
    intro I _ i x hx
    rw [Box.splitLower_def hx, Box.splitUpper_def hx]
    fin_cases i <;> simp [← WithBot.optionSome_eq_some, ← map_add, ← add_apply]

/-- The value of `ofBiadditive B` at a box `J` is `B` at the side lengths of `J` in the directions
`0` and `1`. -/
@[simp]
theorem ofBiadditive_apply (B : ℝ →+ ℝ →+ M) (J : Box (Fin 2)) :
    ofBiadditive B J = B (J.upper 0 - J.lower 0) (J.upper 1 - J.lower 1) := by
  -- This unfolds `BoxAdditiveMap.ofMapSplitAdd`, which has no coercion lemma in Mathlib.
  simp [ofBiadditive, ofMapSplitAdd]

end BoxIntegral.BoxAdditiveMap
