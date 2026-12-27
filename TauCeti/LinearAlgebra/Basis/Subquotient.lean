/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.QuotientSpan
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Span.Basic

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

/-- The map from the subquotient to the quotient of the whole module. -/
private noncomputable def subquotientToQuotient :
    (span R (b '' t)).Subquotient (span R (b '' s)) →ₗ[R] M ⧸ span R (b '' s) :=
  mapQ _ _ (span R (b '' t)).subtype le_rfl

private theorem subquotientToQuotient_mk (x : span R (b '' t)) :
    b.subquotientToQuotient s t (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x : M) := by
  rw [subquotientToQuotient, mapQ_apply, subtype_apply]

/-- The class of `b i` in the subquotient, for `i ∈ t` and `i ∉ s`. -/
private noncomputable def subquotientVector (i : (t \ s : Set ι)) :
    (span R (b '' t)).Subquotient (span R (b '' s)) :=
  Submodule.Quotient.mk ⟨b i, subset_span (Set.mem_image_of_mem b i.property.1)⟩

private theorem linearIndependent_subquotientVector :
    LinearIndependent R (b.subquotientVector s t) := by
  refine LinearIndependent.of_comp (b.subquotientToQuotient s t) ?_
  have h := (b.quotientSpanImage s).linearIndependent.comp
    (Set.inclusion (Set.sdiff_subset_compl t s)) (Set.inclusion_injective _)
  simpa only [Function.comp_def, quotientSpanImage_apply, Set.coe_inclusion, subquotientVector,
    subquotientToQuotient_mk] using h

private theorem top_le_span_range_subquotientVector :
    ⊤ ≤ span R (Set.range (b.subquotientVector s t)) := by
  have hb (i : t) : b i ∈ span R (b '' t) := subset_span (Set.mem_image_of_mem b i.property)
  have h := span_image_eq_top_of_surjective
    ((span_range_subtype_eq_top_iff _ hb).2 (by rw [Set.image_eq_range]))
    (mkQ_surjective ((span R (b '' s)).comap (span R (b '' t)).subtype))
  rw [← Set.range_comp, span_range_eq_span_range_comp_of_eq_zero
    (Set.inclusion (Set.sdiff_subset (s := t) (t := s)))] at h
  · unfold subquotientVector
    simpa only [Function.comp_def, mkQ_apply, Set.coe_inclusion] using h.ge
  · intro i hi
    rw [Set.range_inclusion, Set.mem_ofPred_eq, Set.mem_sdiff, not_and_not_right] at hi
    rw [Function.comp_apply, mkQ_apply, Subquotient.mk_eq_zero_iff]
    exact subset_span (Set.mem_image_of_mem b (hi i.property))

/-- The classes of the `b i` with `i ∈ t` and `i ∉ s`, as a basis of the subquotient of the span of
the `b i` with `i ∈ t` by the span of the `b i` with `i ∈ s`. -/
noncomputable def subquotientSpanImage :
    Basis (t \ s : Set ι) R ((span R (b '' t)).Subquotient (span R (b '' s))) :=
  .mk (b.linearIndependent_subquotientVector s t) (b.top_le_span_range_subquotientVector s t)

/-- The basis vector at an index `i` is the class of `b i`. -/
@[simp]
theorem subquotientSpanImage_apply (i : (t \ s : Set ι)) :
    b.subquotientSpanImage s t i =
      Submodule.Quotient.mk ⟨b i, subset_span (Set.mem_image_of_mem b i.property.1)⟩ := by
  rw [subquotientSpanImage, mk_apply, subquotientVector]

/-- The coordinates of the class of `x` are the coordinates of `x` at the indices in `t` outside
`s`. -/
@[simp]
theorem subquotientSpanImage_repr_mk (x : span R (b '' t)) (i : (t \ s : Set ι)) :
    (b.subquotientSpanImage s t).repr (Submodule.Quotient.mk x) i = b.repr x i := by
  -- compare with the coordinates in the quotient of the whole module
  have h := (b.subquotientSpanImage s t).comp_apply_eq_of_apply
    ((b.subquotientSpanImage s t).coord i) LinearMap.id
    ((b.quotientSpanImage s).coord ⟨i, i.property.2⟩) (b.subquotientToQuotient s t) (fun j => ?_)
    (Submodule.Quotient.mk x)
  · rwa [LinearMap.id_apply, coord_apply, coord_apply, subquotientToQuotient_mk,
      quotientSpanImage_repr_mk] at h
  · rw [LinearMap.id_apply, coord_apply, coord_apply, repr_self, subquotientSpanImage_apply,
      subquotientToQuotient_mk, quotientSpanImage_repr_mk, repr_self]
    exact (Finsupp.single_apply_left Subtype.val_injective j i (1 : R)).symm

end Module.Basis
