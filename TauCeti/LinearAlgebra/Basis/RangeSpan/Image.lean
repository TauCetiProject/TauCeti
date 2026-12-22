/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.Span.ComplementaryImage

/-!
# The span of part of a basis over a smaller ring

Let `b` be a basis of an `R`-module `M`, let `s` be a set of indices, and let `A` be a semiring that
acts on `M` through `R`. The `A`-span of the `b i` with `i ∈ s` is the intersection of the `A`-span
of `b` with the `R`-span of the `b i` with `i ∈ s`. If `R` is an algebra over a commutative semiring
`A`, it consists of the vectors whose coordinates are in the image of `A` and vanish outside `s`.

## Main results

* `Module.Basis.span_range_inf_span_image`: the span as an intersection.
* `Module.Basis.mem_span_image_iff_forall_repr_mem`: the span in coordinates.
-/

public section

open Submodule

namespace Module.Basis

variable {A R M ι : Type*} [AddCommMonoid M]

/-- The `A`-span of part of a basis `b` is the intersection of the `A`-span of `b` with the `R`-span
of that part. -/
theorem span_range_inf_span_image [Semiring A] [Semiring R] [SMul A R] [Module R M] [Module A M]
    [IsScalarTower A R M] (b : Basis ι R M) (s : Set ι) :
    span A (Set.range b) ⊓ (span R (b '' s)).restrictScalars A = span A (b '' s) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (le_inf (span_mono (Set.image_subset_range b s)) (span_le_restrictScalars A R _))
  obtain ⟨hx, hxs⟩ := mem_inf.1 hx
  rw [← span_image_sup_span_image_compl b s] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hx
  -- The part `z` outside `s` has no coordinates outside `s` either, so it is `0`.
  have hy' := b.mem_span_image_iff_repr_eq_zero.1 (span_le_restrictScalars A R _ hy)
  have hz' := b.mem_span_image_iff_repr_eq_zero.1 (span_le_restrictScalars A R _ hz)
  have hxs' := b.mem_span_image_iff_repr_eq_zero.1 ((restrictScalars_mem A _ _).1 hxs)
  have hz0 : z = 0 := b.repr.map_eq_zero_iff.1 <| Finsupp.ext fun i ↦ by
    by_cases hi : i ∈ s
    · exact hz' i (Set.notMem_compl_iff.2 hi)
    · simpa [hy' i hi] using hxs' i hi
  rwa [hz0, add_zero]

/-- A vector is in the `A`-span of the `b i` with `i ∈ s` if and only if its coordinates are in the
image of `A` and those outside `s` are `0`. -/
theorem mem_span_image_iff_forall_repr_mem [CommSemiring A] [Semiring R] [Algebra A R] [Module R M]
    [Module A M] [IsScalarTower A R M] (b : Basis ι R M) (s : Set ι) {x : M} :
    x ∈ span A (b '' s) ↔
      ∀ i, b.repr x i ∈ Set.range (algebraMap A R) ∧ (i ∉ s → b.repr x i = 0) := by
  rw [← span_range_inf_span_image, mem_inf, restrictScalars_mem,
    b.mem_span_range_iff_forall_repr_mem, b.mem_span_image_iff_repr_eq_zero, forall_and]

end Module.Basis
