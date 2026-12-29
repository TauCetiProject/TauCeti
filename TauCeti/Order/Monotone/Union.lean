/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Monotone.Defs

/-!
# Strict monotonicity on unions with sets of bounds

Let `f` be a self-map of a partial order that maps a set `V` into itself and fixes every point
outside `V`. Such a map does not change how the elements of `V` compare with a lower or upper bound
of `V` that is not in `V`. So if `f` is strictly increasing on a set `W`, then it remains strictly
increasing after these bounds are added to `W`.

Mathlib's `StrictMonoOn.union` treats two sets on either side of a common endpoint instead.

## Main results

* `StrictMonoOn.union_lowerBounds_union_upperBounds_sdiff`: strict monotonicity on `W` extends to
  the union of `W` and the set of the lower and upper bounds of `V` outside `V`.

## References

* The statement generalizes `blockShift_lt_iff_of_separated` and `lt_blockShift_iff_of_separated` in
  `EnumerativeCombinatorics/Permutation/CDIndex/PsiOperator.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, where `f` is a cyclic shift of a set `V` of elements of
  `Fin n`.
-/

public section

/-- If `f` maps `V` into itself, fixes every point outside `V` and is strictly increasing on a set
`W`, then it is strictly increasing on the union of `W` and the set of the lower and upper bounds of
`V` that do not belong to `V`. -/
theorem StrictMonoOn.union_lowerBounds_union_upperBounds_sdiff {α : Type*} [PartialOrder α]
    {f : α → α} {V W : Set α} (hW : StrictMonoOn f W) (hV : Set.MapsTo f V V)
    (hfix : ∀ x ∉ V, f x = x) :
    StrictMonoOn f (W ∪ ((lowerBounds V ∪ upperBounds V) \ V)) := by
  rintro x (hx | ⟨hx, hxV⟩) y (hy | ⟨hy, hyV⟩) hxy
  · exact hW hx hy hxy
  · rw [hfix y hyV]
    by_cases hxV : x ∈ V
    · exact ((hy.resolve_left fun h ↦ (h hxV).not_gt hxy) (hV hxV)).lt_of_ne
        (ne_of_mem_of_not_mem (hV hxV) hyV)
    · rwa [hfix x hxV]
  all_goals
    rw [hfix x hxV]
    by_cases hyV : y ∈ V
    · exact ((hx.resolve_right fun h ↦ (h hyV).not_gt hxy) (hV hyV)).lt_of_ne'
        (ne_of_mem_of_not_mem (hV hyV) hxV)
    · rwa [hfix y hyV]
