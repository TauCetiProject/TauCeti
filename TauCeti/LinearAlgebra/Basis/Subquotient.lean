/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.QuotientSpan

/-!
# Subquotients of a module by spans of parts of a basis

Let `b` be a basis of an `R`-module `M`, indexed by `ι`, and let `s` and `t` be sets of indices. The
classes of the `b i` with `i ∈ t` and `i ∉ s` form a basis of the image of the span of the `b i`
with `i ∈ t` in the quotient of `M` by the span of the `b i` with `i ∈ s`. For `s ⊆ t` this image is
the quotient of the larger span by the smaller one, for example a quotient of two successive steps
of a filtration of `M` by spans of parts of `b`.

The case where `t` contains all indices is `Module.Basis.quotientSpanImage`.

## Main definitions

* `Module.Basis.subquotientSpanImage`: the basis of this image, indexed by `t \ s`.

## Main results

* `Module.Basis.coe_subquotientSpanImage_apply`, `Module.Basis.subquotientSpanImage_repr_mk`: the
  vectors and the coordinates of this basis.
-/

public section

open Submodule

namespace Module.Basis

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (b : Basis ι R M) (s t : Set ι)

private theorem linearIndependent_mk_diff :
    LinearIndependent R fun i : (t \ s : Set ι) =>
      (Submodule.Quotient.mk (b i) : M ⧸ span R (b '' s)) := by
  have h := (b.quotientSpanImage s).linearIndependent.comp
    (fun i : (t \ s : Set ι) => (⟨i, i.property.2⟩ : (sᶜ : Set ι)))
    fun _ _ hij => Subtype.ext (congrArg (fun k : (sᶜ : Set ι) => k.val) hij)
  simpa only [Function.comp_def, quotientSpanImage_apply] using h

private theorem span_range_mk_diff :
    span R (Set.range fun i : (t \ s : Set ι) =>
      (Submodule.Quotient.mk (b i) : M ⧸ span R (b '' s))) =
        (span R (b '' t)).map (span R (b '' s)).mkQ := by
  rw [map_span]
  refine le_antisymm (span_mono ?_) (span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨b i, ⟨i, i.property.1, rfl⟩, mkQ_apply _ _⟩
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [mkQ_apply, SetLike.mem_coe]
    by_cases his : i ∈ s
    · rw [(Submodule.Quotient.mk_eq_zero _).2 (subset_span (Set.mem_image_of_mem b his))]
      exact zero_mem _
    · exact subset_span (Set.mem_range_self (⟨i, hi, his⟩ : (t \ s : Set ι)))

/-- The classes of the `b i` with `i ∈ t` and `i ∉ s`, as a basis of the image of the span of the
`b i` with `i ∈ t` in the quotient of `M` by the span of the `b i` with `i ∈ s`. -/
noncomputable def subquotientSpanImage :
    Basis (t \ s : Set ι) R ((span R (b '' t)).map (span R (b '' s)).mkQ) :=
  (Basis.span (b.linearIndependent_mk_diff s t)).map (.ofEq _ _ (b.span_range_mk_diff s t))

/-- The basis vector at an index `i` is the class of `b i`. -/
@[simp]
theorem coe_subquotientSpanImage_apply (i : (t \ s : Set ι)) :
    (b.subquotientSpanImage s t i : M ⧸ span R (b '' s)) = Submodule.Quotient.mk (b i) := by
  rw [subquotientSpanImage, map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]

/-- The coordinates in the basis of the image are those in the basis of the whole quotient. -/
theorem subquotientSpanImage_repr_apply (y : (span R (b '' t)).map (span R (b '' s)).mkQ)
    (i : (t \ s : Set ι)) :
    (b.subquotientSpanImage s t).repr y i = (b.quotientSpanImage s).repr y ⟨i, i.property.2⟩ := by
  classical
  have h : FunLike.evalLinearMap R _ i ∘ₗ (b.subquotientSpanImage s t).repr.toLinearMap =
      FunLike.evalLinearMap R _ (⟨i, i.property.2⟩ : (sᶜ : Set ι)) ∘ₗ
        (b.quotientSpanImage s).repr.toLinearMap ∘ₗ
          ((span R (b '' t)).map (span R (b '' s)).mkQ).subtype := by
    refine (b.subquotientSpanImage s t).ext fun j => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
      repr_self, subtype_apply, coe_subquotientSpanImage_apply, quotientSpanImage_repr_mk,
      Finsupp.single_apply, Subtype.ext_iff]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    subtype_apply] using LinearMap.congr_fun h y

/-- The coordinates of the class of `x` are the coordinates of `x` at the indices in `t` outside
`s`. -/
@[simp]
theorem subquotientSpanImage_repr_mk {x : M}
    (hx : Submodule.Quotient.mk x ∈ (span R (b '' t)).map (span R (b '' s)).mkQ)
    (i : (t \ s : Set ι)) : (b.subquotientSpanImage s t).repr ⟨_, hx⟩ i = b.repr x i := by
  rw [subquotientSpanImage_repr_apply, quotientSpanImage_repr_mk]

end Module.Basis
