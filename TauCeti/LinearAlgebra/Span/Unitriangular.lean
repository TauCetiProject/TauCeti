/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.WellFounded
import Mathlib.Order.RelClasses
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Spans of families that are unitriangular for a rank function

Let `f` rank the indices of two families `x` and `z` by a well-founded preorder, and suppose that
each `z i` is `x i` plus a combination of the `x j` of smaller rank. Then `x` and `z` span the same
submodule on every set of indices that is closed under passing to smaller rank.

For indices that carry a well-founded order themselves, this is
`TauCeti.Submodule.span_image_eq_span_image_of_isLowerSet`.

## Main results

* `TauCeti.Submodule.span_image_eq_span_image_of_sub_mem_span_image_apply_lt`: over a
  well-founded preorder, the two families span the same submodule on a set closed under passing to
  smaller rank.
-/

public section

namespace TauCeti.Submodule

/-- Let `f` rank the indices by a well-founded preorder. A set `s` of indices that is closed under
passing to smaller rank spans the same submodule through `x` and through `z` when every `z i` with
`i ∈ s` is `x i` plus a combination of the `x j` of smaller rank. -/
theorem span_image_eq_span_image_of_sub_mem_span_image_apply_lt {R M ι α : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [Preorder α] [WellFoundedLT α] (f : ι → α) {x z : ι → M}
    {s : Set ι}
    (h : ∀ i ∈ s, z i - x i ∈ _root_.Submodule.span R (x '' {j | f j < f i}))
    (hs : ∀ i ∈ s, ∀ j, f j < f i → j ∈ s) :
    _root_.Submodule.span R (z '' s) = _root_.Submodule.span R (x '' s) := by
  -- Order the indices so that `i` is below `j` when they are equal or `i` has smaller rank.
  let : PartialOrder ι := partialOrderOfSO (InvImage (· < ·) f)
  have : WellFoundedLT ι := InvImage.wf f wellFounded_lt
  refine span_image_eq_span_image_of_isLowerSet h ?_
  rintro i j (rfl | hji) hi
  exacts [hi, hs i hi j hji]

end TauCeti.Submodule
