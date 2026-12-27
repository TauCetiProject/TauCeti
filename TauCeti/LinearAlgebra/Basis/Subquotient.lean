/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.QuotientSpan
public import TauCeti.LinearAlgebra.Quotient.Subquotient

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
    (fun i : (t \ s : Set ι) => (⟨i, i.property.2⟩ : (sᶜ : Set ι)))
    fun _ _ hij => Subtype.ext (congrArg (fun k : (sᶜ : Set ι) => k.val) hij)
  simpa only [Function.comp_def, quotientSpanImage_apply, subquotientVector,
    subquotientToQuotient_mk] using h

private theorem top_le_span_range_subquotientVector :
    ⊤ ≤ span R (Set.range (b.subquotientVector s t)) := by
  suffices h : ∀ x (hx : x ∈ span R (b '' t)),
      (Submodule.Quotient.mk ⟨x, hx⟩ : (span R (b '' t)).Subquotient (span R (b '' s))) ∈
        span R (Set.range (b.subquotientVector s t)) by
    intro y _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact h x x.property
  intro x hx
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    by_cases his : i ∈ s
    · rw [(Subquotient.mk_eq_zero_iff _).2 (subset_span (Set.mem_image_of_mem b his))]
      exact zero_mem _
    · exact subset_span ⟨⟨i, hi, his⟩, by rw [subquotientVector]⟩
  | zero =>
    rw [(Subquotient.mk_eq_zero_iff _).2 (zero_mem _)]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [← AddMemClass.mk_add_mk _ x y hx hy, Submodule.Quotient.mk_add]
    exact add_mem ihx ihy
  | smul a x hx ih =>
    rw [← SetLike.mk_smul_mk _ a x hx, Submodule.Quotient.mk_smul]
    exact smul_mem _ a ih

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
  classical
  -- compare with the coordinates in the quotient of the whole module
  have h : FunLike.evalLinearMap R _ i ∘ₗ (b.subquotientSpanImage s t).repr.toLinearMap =
      FunLike.evalLinearMap R _ (⟨i, i.property.2⟩ : (sᶜ : Set ι)) ∘ₗ
        (b.quotientSpanImage s).repr.toLinearMap ∘ₗ b.subquotientToQuotient s t := by
    refine (b.subquotientSpanImage s t).ext fun j => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
      repr_self]
    rw [subquotientSpanImage_apply, subquotientToQuotient_mk, quotientSpanImage_repr_mk, repr_self]
    simp only [Finsupp.single_apply, Subtype.ext_iff]
  have h1 := LinearMap.congr_fun h (Submodule.Quotient.mk x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply] at h1
  rw [h1, subquotientToQuotient_mk, quotientSpanImage_repr_mk]

end Module.Basis
