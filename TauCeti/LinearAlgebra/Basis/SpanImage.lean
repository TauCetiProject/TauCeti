/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.CoordinateSubspace

/-!
# The span of part of a basis

Let `b` be a basis of an `R`-module `M`, indexed by `ι`, and let `t` be a set of indices. The `b i`
with `i ∈ t` are a basis of their span, and the coordinates of a vector of the span in this basis
are its coordinates in `b`. If `s` is another set of indices, then the vectors of the span that lie
in the span of the `b i` with `i ∈ s` are the span of the `b i` with `i` in both sets.

For the `b i` with `w i = c`, where `w` is a function on the indices, see also
`Module.Basis.spanImageFiber`.

## Main definitions

* `Module.Basis.spanImage`: the `b i` with `i ∈ t`, as a basis of their span.

## Main results

* `Module.Basis.spanImage_apply`, `Module.Basis.spanImage_repr_apply`: the vectors and the
  coordinates of this basis.
* `Module.Basis.comap_subtype_span_image`: the intersection with the span of another part of `b`.
-/

public section

open Submodule

namespace Module.Basis

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (b : Basis ι R M) (s t : Set ι)

/-- The `b i` with `i ∈ t`, as a basis of their span. -/
noncomputable def spanImage : Basis t R (span R (b '' t)) :=
  (Basis.span (b.linearIndependent.comp _ Subtype.val_injective)).map
    (.ofEq _ _ (by rw [Set.range_comp, Subtype.range_coe]))

/-- The basis vector at an index `i` is `b i`. -/
@[simp]
theorem spanImage_apply (i : t) : (b.spanImage t i : M) = b i := by
  rw [spanImage, map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply, Function.comp_apply]

/-- The coordinates of a vector of the span are its coordinates in `b`. -/
@[simp]
theorem spanImage_repr_apply (x : span R (b '' t)) (i : t) :
    (b.spanImage t).repr x i = b.repr x i := by
  refine (b.spanImage t).comp_apply_eq_of_apply ((b.spanImage t).coord i) LinearMap.id
    (b.coord i) (span R (b '' t)).subtype (fun j => ?_) x
  rw [LinearMap.id_apply, coord_apply, repr_self, subtype_apply, coord_apply, spanImage_apply,
    repr_self]
  exact (Finsupp.single_apply_left Subtype.val_injective j i (1 : R)).symm

/-- The vectors of the span of the `b i` with `i ∈ t` that lie in the span of the `b i` with `i ∈ s`
are the span of the basis vectors at the indices of `t` that lie in `s`. -/
theorem comap_subtype_span_image :
    (span R (b '' s)).comap (span R (b '' t)).subtype =
      span R (b.spanImage t '' (Subtype.val ⁻¹' s)) :=
  (b.spanImage t).comap_span_image_of_apply_mem_span_singleton b (injective_subtype _)
    (fun i => by rw [subtype_apply, spanImage_apply]; exact mem_span_singleton_self _) s

end Module.Basis
