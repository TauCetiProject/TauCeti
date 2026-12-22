/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The spans of two complementary parts of a family

Let `v` be a family of vectors indexed by `ι`, and let `s` be a set of indices. The spans of the
`v i` with `i ∈ s` and with `i ∉ s` together are the span of `v`. If `v` is linearly independent
over a semiring `R`, then these two spans are complementary in the span of `v`, also when the spans
are taken over a semiring `A` that acts on the module through `R`. No injectivity of `A → R` is
needed.

## Main results

* `Submodule.span_image_sup_span_image_compl`: the sum of the two spans.
* `LinearIndependent.disjoint_span_image_of_isScalarTower`: disjointness over `A`.
* `LinearIndependent.isCompl_submoduleOf_span_image`: the two complementary summands.
-/

public section

open Submodule

/-- The spans of the `v i` with `i ∈ s` and with `i ∉ s` together are the span of `v`. -/
theorem Submodule.span_image_sup_span_image_compl {A M ι : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] (v : ι → M) (s : Set ι) :
    span A (v '' s) ⊔ span A (v '' sᶜ) = span A (Set.range v) := by
  rw [← span_union, Set.image_union_image_compl_eq_range]

namespace LinearIndependent

variable {A R M ι : Type*} [Semiring A] [Semiring R] [SMul A R] [AddCommMonoid M] [Module A M]
  [Module R M] [IsScalarTower A R M] {v : ι → M}

variable (A) in
/-- For a family that is linearly independent over `R`, the `A`-spans of two disjoint parts meet in
`0`. -/
theorem disjoint_span_image_of_isScalarTower (hv : LinearIndependent R v) {s t : Set ι}
    (hst : Disjoint s t) : Disjoint (span A (v '' s)) (span A (v '' t)) :=
  disjoint_def.2 fun x hx hx' ↦ disjoint_def.1 (hv.disjoint_span_image hst) x
    (span_le_restrictScalars A R _ hx) (span_le_restrictScalars A R _ hx')

variable (A) in
/-- **The span of part of a linearly independent family is a direct summand.** For complementary
sets `s` and `t` of indices, the `A`-spans of the `v i` with `i ∈ s` and with `i ∈ t` are
complementary submodules of the `A`-span of `v`. -/
theorem isCompl_submoduleOf_span_image (hv : LinearIndependent R v) {s t : Set ι}
    (hst : IsCompl s t) :
    IsCompl ((span A (v '' s)).submoduleOf (span A (Set.range v)))
      ((span A (v '' t)).submoduleOf (span A (Set.range v))) := by
  refine ⟨disjoint_def.2 fun x hx hx' ↦ Subtype.ext (disjoint_def.1
    (hv.disjoint_span_image_of_isScalarTower A hst.disjoint) x hx hx'), ?_⟩
  rw [codisjoint_iff, ← submoduleOf_sup_of_le (span_mono (Set.image_subset_range v s))
    (span_mono (Set.image_subset_range v t)), ← hst.compl_eq, span_image_sup_span_image_compl,
    submoduleOf_self]

end LinearIndependent
