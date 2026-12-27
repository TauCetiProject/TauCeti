/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.QuotientSpan
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.CoordinateSubspace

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

/-- The `b i` with `i ∈ t`, as a basis of their span. -/
private noncomputable def spanImage : Basis t R (span R (b '' t)) :=
  (Basis.span (b.linearIndependent.comp _ Subtype.val_injective)).map
    (.ofEq _ _ (by rw [Set.range_comp, Subtype.range_coe]))

private theorem spanImage_apply (i : t) : (b.spanImage t i : M) = b i := by
  rw [spanImage, map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply, Function.comp_apply]

private theorem spanImage_repr_apply (x : span R (b '' t)) (i : t) :
    (b.spanImage t).repr x i = b.repr x i := by
  refine (b.spanImage t).comp_apply_eq_of_apply ((b.spanImage t).coord i) LinearMap.id
    (b.coord i) (span R (b '' t)).subtype (fun j => ?_) x
  rw [LinearMap.id_apply, coord_apply, repr_self, subtype_apply, coord_apply, spanImage_apply,
    repr_self]
  exact (Finsupp.single_apply_left Subtype.val_injective j i (1 : R)).symm

private theorem comap_subtype_span_image :
    (span R (b '' s)).comap (span R (b '' t)).subtype =
      span R (b.spanImage t '' (Subtype.val ⁻¹' s)) :=
  (b.spanImage t).comap_span_image_of_apply_mem_span_singleton b (injective_subtype _)
    (fun i => by rw [subtype_apply, spanImage_apply]; exact mem_span_singleton_self _) s

/-- The indices in `t` that are not in `s`, as a subtype of `t` and as a subtype of `ι`. -/
private def complPreimageEquivSDiff : ((Subtype.val ⁻¹' s)ᶜ : Set t) ≃ (t \ s : Set ι) where
  toFun i := ⟨i.val, i.val.property, i.property⟩
  invFun i := ⟨⟨i, i.property.1⟩, i.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coe_complPreimageEquivSDiff_symm_apply (i : (t \ s : Set ι)) :
    (((complPreimageEquivSDiff s t).symm i).val : ι) = i := rfl

/-- The classes of the `b i` with `i ∈ t` and `i ∉ s`, as a basis of the subquotient of the span of
the `b i` with `i ∈ t` by the span of the `b i` with `i ∈ s`. -/
noncomputable def subquotientSpanImage :
    Basis (t \ s : Set ι) R ((span R (b '' t)).Subquotient (span R (b '' s))) :=
  (((b.spanImage t).quotientSpanImage (Subtype.val ⁻¹' s)).map
    (quotEquivOfEq _ _ (b.comap_subtype_span_image s t)).symm).reindex
      (complPreimageEquivSDiff s t)

/-- The basis vector at an index `i` is the class of `b i`. -/
@[simp]
theorem subquotientSpanImage_apply (i : (t \ s : Set ι)) :
    b.subquotientSpanImage s t i =
      Submodule.Quotient.mk ⟨b i, subset_span (Set.mem_image_of_mem b i.property.1)⟩ := by
  rw [subquotientSpanImage, reindex_apply, map_apply, quotientSpanImage_apply,
    LinearEquiv.symm_apply_eq, quotEquivOfEq_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [spanImage_apply, coe_complPreimageEquivSDiff_symm_apply]

/-- The coordinates of the class of `x` are the coordinates of `x` at the indices in `t` outside
`s`. -/
@[simp]
theorem subquotientSpanImage_repr_mk (x : span R (b '' t)) (i : (t \ s : Set ι)) :
    (b.subquotientSpanImage s t).repr (Submodule.Quotient.mk x) i = b.repr x i := by
  rw [subquotientSpanImage, repr_reindex_apply, map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, quotEquivOfEq_mk, quotientSpanImage_repr_mk, spanImage_repr_apply,
    coe_complPreimageEquivSDiff_symm_apply]

end Module.Basis
