/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.QuotientSpan
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Basis.Span.Image

/-!
# Subquotients of a module by spans of parts of a basis

Let `b` be a basis of an `R`-module `M`, indexed by `ι`, and let `s` and `t` be sets of indices. The
classes of the `b i` with `i ∈ t` and `i ∉ s` form a basis of the subquotient
`Submodule.Subquotient` of the span of the `b i` with `i ∈ t` by the span of the `b i` with `i ∈ s`,
and the coordinates of the class of `x` are those of `x`. An example is the quotient of two
successive steps of a filtration of `M` by spans of parts of `b`.

For the quotient of `M` itself by the span of the `b i` with `i ∈ s` see
`Module.Basis.quotientSpanImage`.

## Main definitions

* `Module.Basis.subquotientSpanImage`: the basis of the subquotient, indexed by `t \ s`.

## Main results

* `Module.Basis.subquotientSpanImage_apply`, `Module.Basis.subquotientSpanImage_repr_mk`: the
  vectors and the coordinates of this basis.
-/

public section

open Submodule

namespace Module.Basis

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (b : Basis ι R M) (s t : Set ι)

/-- The classes of the `b i` with `i ∈ t` and `i ∉ s`, as a basis of the subquotient of the span of
the `b i` with `i ∈ t` by the span of the `b i` with `i ∈ s`. -/
noncomputable def subquotientSpanImage :
    Basis (t \ s : Set ι) R ((span R (b '' t)).Subquotient (span R (b '' s))) :=
  (((b.spanImage t).quotientSpanImage (Subtype.val ⁻¹' s)).map
    (quotEquivOfEq _ _ (b.comap_subtype_span_image s t)).symm).reindex <|
      -- the indices in `t` outside `s`, as a set in `t` and as a set in `ι`
      (Set.equivOfEq (t := {i : t | (i : ι) ∉ s}) (by ext; simp)).trans <|
        (Equiv.Set.sep t (· ∉ s)).symm.trans (Set.equivOfEq (by ext; simp))

/-- The basis vector at an index `i` is the class of `b i`. -/
@[simp]
theorem subquotientSpanImage_apply (i : (t \ s : Set ι)) :
    b.subquotientSpanImage s t i =
      Submodule.Quotient.mk ⟨b i, subset_span (Set.mem_image_of_mem b i.property.1)⟩ := by
  rw [subquotientSpanImage, reindex_apply, map_apply, quotientSpanImage_apply,
    LinearEquiv.symm_apply_eq, quotEquivOfEq_mk]
  -- the equivalence of the index sets does not change the underlying index in `ι`
  exact congrArg _ (Subtype.ext ((b.spanImage_apply t _).trans rfl))

/-- The coordinates of the class of `x` are the coordinates of `x` at the indices in `t` outside
`s`. -/
@[simp]
theorem subquotientSpanImage_repr_mk (x : span R (b '' t)) (i : (t \ s : Set ι)) :
    (b.subquotientSpanImage s t).repr (Submodule.Quotient.mk x) i = b.repr x i := by
  rw [subquotientSpanImage, repr_reindex_apply, map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, quotEquivOfEq_mk, quotientSpanImage_repr_mk, spanImage_repr_apply]
  -- the equivalence of the index sets does not change the underlying index in `ι`
  rfl

end Module.Basis
