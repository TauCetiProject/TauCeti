/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Spans of complementary subfamilies

For a family `v` of vectors and a set `s` of indices, the span of the `v i` with `i ∈ s` and the
span of the `v i` with `i ∉ s` together are the span of `v`.

## Main results

* `Submodule.span_image_sup_span_image_compl`: the spans of two complementary subfamilies of any
  family together are the span of the family.
-/

public section

namespace Submodule

/-- The spans of the `v i` with `i ∈ s` and with `i ∉ s` together are the span of `v`. -/
theorem span_image_sup_span_image_compl {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (v : ι → M) (s : Set ι) :
    span R (v '' s) ⊔ span R (v '' sᶜ) = span R (Set.range v) := by
  rw [← span_union, Set.image_union_image_compl_eq_range]

end Submodule
