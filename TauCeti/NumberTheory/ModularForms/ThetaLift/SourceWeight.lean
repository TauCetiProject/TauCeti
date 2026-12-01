/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight

/-!
# Box count for theta-lift source weights

Full-height columns contribute only to the determinant factor. In rank at least two, a source
weight with first-row increment `a` at each selected place and zero increment at each remaining
summed place contributes `a` boxes per selected place in the summation domain after determinant
normalization. In ranks zero and one there are no boxes below full height.

This calculation follows `New.Data.sum_height_mul_columnCount_le` of
[lsernau/grh-lean, `New/UpperBound/Size/ShortColumns.lean`][short-proof]. Here we count boxes
in the determinant-normalized Young diagrams directly.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open TauCeti

namespace Finset

/-- Sum the determinant-normalized box counts over `s`. In rank at least two, each place in `s`
satisfying `p` has first-row increment `a` and contributes `a` boxes; the other places in `s`
have zero increment and contribute nothing. In ranks zero and one the total is zero for all
weights. The constants `c` allow independent determinant twists. -/
theorem sum_card_detShiftShape_of_val_eq_add_ite {ι : Type*} {n : ℕ}
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] (l : ι → DominantWeight n)
    (a : ℕ) (c : ι → ℤ)
    (hl : 1 < n → ∀ τ ∈ s, ∀ i, (l τ).val i = c τ + if i.val = 0 ∧ p τ then (a : ℤ) else 0) :
    (∑ τ ∈ s, (l τ).detShiftShape.card) = if 1 < n then #(s.filter p) * a else 0 := by
  by_cases hn : 1 < n
  · rw [ite_eq_left hn]
    calc
      _ = ∑ τ ∈ s, if p τ then a else 0 := by
        refine sum_congr rfl fun τ hτ ↦ ?_
        rw [(l τ).card_detShiftShape_of_val_eq_add_ite _ (c τ) ?_, ite_eq_left hn]
        intro _ i
        by_cases hp : p τ <;> simp [hl hn τ hτ, hp]
      _ = _ := by rw [← sum_filter]; simp
  · simp [hn, DominantWeight.card_detShiftShape_of_le_one _ (Nat.le_of_not_gt hn)]

end Finset
