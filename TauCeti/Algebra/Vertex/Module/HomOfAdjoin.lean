/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Identities
public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Subalgebra

/-!
# Weak-module morphisms out of generating states

Let `s` be a set of states generating the formal vertex algebra `A`. A linear map `f : M → N`
between weak modules that intertwines the modes of every `a ∈ s`,
`f (a₍ₙ₎ x) = a₍ₙ₎ (f x)`, intertwines the modes of every state. The states whose modes `f`
intertwines contain the vacuum, whose field is the identity, and are closed under the products
`a₍ₙ₎ b`: by the module Jacobi identity, the field of `a₍ₙ₎ b` on a weak module is the `n`-th
product of the fields of `a` and `b` (`WeakModule.field_ncoeff_apply`), and `n`-th products of
fields are natural for maps intertwining the factors (`VertexOperator.comp_ncoeff_nthProduct`).
So they form a vertex subalgebra containing `s`, which is everything.

This is the module analogue of `TauCeti.FormalVertexAxioms.Hom.ofAdjoinEqTop`.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.Hom.ofAdjoinEqTop`: a linear map intertwining the modes
  of a generating set is a weak-module morphism.
* `TauCeti.FormalVertexAxioms.WeakModule.ext_of_adjoin_eq_top`: two weak-module structures on the
  same space whose fields agree on a generating set are equal.
-/

public section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {A : FormalVertexAxioms R V}

namespace Hom

variable {B : A.WeakModule M} {C : A.WeakModule N}

/-- The states whose modes a linear map between weak modules intertwines form a vertex
subalgebra. -/
private def intertwiningSubalgebra (B : A.WeakModule M) (C : A.WeakModule N) (f : M →ₗ[R] N) :
    A.VertexSubalgebra where
  carrier := {a | ∀ n : ℤ, f ∘ₗ (B.field a)[[n]] = (C.field a)[[n]] ∘ₗ f}
  add_mem' {a b} ha hb n := by
    simp only [map_add, Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp, ha n, hb n]
  zero_mem' n := by simp
  smul_mem' r a ha n := by
    simp only [map_smul, Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp, ha n]
  vacuum_mem' n := by
    simp only [B.field_vacuum, C.field_vacuum, VertexOperator.ncoeff_idField]
    split_ifs <;> simp [Module.End.one_eq_id]
  ncoeff_field_apply_mem' {a b} n ha hb m := by
    rw [B.field_ncoeff_apply, C.field_ncoeff_apply]
    exact VertexOperator.comp_ncoeff_nthProduct f ha hb n m

/-- **Weak-module morphisms out of generating states.** If the states `s` generate `A`, a linear
map between weak modules intertwining the modes of every `a ∈ s` is a morphism. -/
def ofAdjoinEqTop (f : M →ₗ[R] N) {s : Set V} (hs : VertexSubalgebra.adjoin A s = ⊤)
    (hf : ∀ a ∈ s, ∀ (n : ℤ) (x : M), f (((B.field a)[[n]]) x) = ((C.field a)[[n]]) (f x)) :
    Hom B C where
  toLinearMap := f
  map_ncoeff_field_apply' a n x := by
    have ha : a ∈ intertwiningSubalgebra B C f :=
      VertexSubalgebra.adjoin_le (S := intertwiningSubalgebra B C f)
        (fun a ha n ↦ LinearMap.ext (hf a ha n)) (hs ▸ VertexSubalgebra.mem_top a)
    exact LinearMap.congr_fun (ha n) x

@[simp]
theorem coe_ofAdjoinEqTop (f : M →ₗ[R] N) {s : Set V} (hs : VertexSubalgebra.adjoin A s = ⊤)
    (hf : ∀ a ∈ s, ∀ (n : ℤ) (x : M), f (((B.field a)[[n]]) x) = ((C.field a)[[n]]) (f x)) :
    ⇑(ofAdjoinEqTop f hs hf : Hom B C) = f :=
  (rfl)

end Hom

/-- **Weak-module structures are determined by a generating set**: two weak modules on the same
space whose fields agree on a set of states generating `A` are equal. -/
theorem ext_of_adjoin_eq_top {s : Set V} (hs : VertexSubalgebra.adjoin A s = ⊤)
    {B C : A.WeakModule M} (h : ∀ a ∈ s, B.field a = C.field a) : B = C := by
  let f : Hom B C := Hom.ofAdjoinEqTop LinearMap.id hs fun a ha n x ↦ by
    rw [LinearMap.id_apply, LinearMap.id_apply, h a ha]
  refine WeakModule.ext (LinearMap.ext fun a ↦ VertexOperator.ext_ncoeff fun n ↦
    LinearMap.ext fun x ↦ ?_)
  exact f.map_ncoeff_field_apply a n x

end TauCeti.FormalVertexAxioms.WeakModule
