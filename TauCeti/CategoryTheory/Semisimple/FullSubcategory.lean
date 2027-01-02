/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
public import TauCeti.CategoryTheory.Simple.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Semisimple full subcategories

Let `P` be a property of objects of a preadditive category `C`. Suppose that
`P` is closed under subobjects and that the inclusion of its full subcategory preserves
monomorphisms, which is automatic if `C` has kernels. An object of the full subcategory is then
semisimple exactly when it is semisimple in `C`: its simple summands are subobjects, so they lie in
the full subcategory and are simple there. No closure under finite products is needed.

Suppose now that `C` is abelian and that the full subcategory is abelian by Mathlib's
`Mathlib.CategoryTheory.Abelian.Subcategory`: `P` contains a zero object and is closed under
kernels, cokernels and finite products. If `C` is finite semisimple, so is the full subcategory, and
an object has the same simple multiplicities in both.

## Main results

* `CategoryTheory.ObjectProperty.isSemisimpleObject_obj_iff`: semisimple objects of the full
  subcategory.
* `CategoryTheory.ObjectProperty.isFiniteSemisimpleCategory_fullSubcategory_iff`: for an abelian
  category `C` and `P` closed under subobjects, the full subcategory is finite semisimple exactly
  when every object satisfying `P` is semisimple in `C`. Closure under kernels does not suffice.
* `CategoryTheory.ObjectProperty.isFiniteSemisimpleCategory_fullSubcategory`: the full subcategory
  is finite semisimple if `C` is.
* `CategoryTheory.ObjectProperty.simpleMultiplicities_obj_simpleClassesEquiv`: if `C` is
  finite semisimple and `P` is closed under subobjects, simple multiplicities in the full
  subcategory are those in `C`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti

/-- Let `C` be preadditive, let `P` be closed under subobjects, and let the
inclusion of its full subcategory preserve monomorphisms. An object of the full subcategory is
semisimple exactly when it is semisimple in `C`. -/
theorem isSemisimpleObject_obj_iff {C : Type*} [Category* C] [Preadditive C]
    {P : ObjectProperty C} [P.ι.PreservesMonomorphisms] [P.IsClosedUnderSubobjects]
    (X : P.FullSubcategory) : IsSemisimpleObject X.obj ↔ IsSemisimpleObject X := by
  constructor
  · intro h
    obtain ⟨ι, _, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.1 h
    -- The summands are subobjects of `X.obj`, so the decomposition takes place in `P`.
    have hS (i : ι) : P (S i) := P.prop_of_mono (biproduct.ι S i ≫ e.inv) X.property
    obtain ⟨_, ⟨e'⟩⟩ := exists_iso_biproduct_of_obj_iso (fun i ↦ ⟨S i, hS i⟩) e
    exact .of_iso_biproduct (fun i ↦ simple_mk (hS i)) e'
  · intro h
    obtain ⟨ι, _, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.1 h
    -- `(P.ι.obj ∘ S) i` unfolds to `(S i).obj`.
    exact .of_iso_biproduct (S := P.ι.obj ∘ S) (fun i ↦ simple_obj (S i))
      (P.ι.mapIso e ≪≫ P.ι.mapBiproduct S)

section Abelian

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) [P.ContainsZero]
  [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]

/-- Let `P` be a property of objects of an abelian category `C` which contains a zero object and is
closed under subobjects, cokernels and finite products. Its full subcategory is finite semisimple if
and only if every object satisfying `P` is semisimple in `C`. -/
theorem isFiniteSemisimpleCategory_fullSubcategory_iff [P.IsClosedUnderSubobjects] :
    IsFiniteSemisimpleCategory P.FullSubcategory ↔ P ≤ IsSemisimpleObject := by
  rw [IsFiniteSemisimpleCategory.iff_forall_isSemisimpleObject]
  exact ⟨fun h X hX ↦ (isSemisimpleObject_obj_iff ⟨X, hX⟩).2 (h _),
    fun h X ↦ (isSemisimpleObject_obj_iff X).1 (h _ X.property)⟩

variable [IsFiniteSemisimpleCategory C]

/-- **A full abelian subcategory of a finite semisimple category is finite semisimple.** Here `P`
contains a zero object and is closed under kernels, cokernels and finite products. -/
instance isFiniteSemisimpleCategory_fullSubcategory [P.IsClosedUnderKernels] :
    IsFiniteSemisimpleCategory P.FullSubcategory :=
  have := P.isClosedUnderSubobjects_of_isStableUnderRetracts
  P.isFiniteSemisimpleCategory_fullSubcategory_iff.2 fun _ _ ↦
    IsFiniteSemisimpleCategory.isSemisimpleObject _

/-- **Simple multiplicities in a full subcategory are the ambient ones.** Let `C` be finite
semisimple, and let `P` contain a zero object and be closed under subobjects, cokernels and finite
products. A simple class of the full subcategory has the same multiplicity in `X` as the
corresponding simple class of `C` has in `X.obj`. -/
@[simp]
theorem simpleMultiplicities_obj_simpleClassesEquiv [P.IsClosedUnderSubobjects]
    (X : P.FullSubcategory) (S : SimpleClasses P.FullSubcategory) :
    simpleMultiplicities X.obj (P.simpleClassesEquiv S) = simpleMultiplicities X S := by
  classical
  obtain ⟨ι, _, T, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.1
    (IsFiniteSemisimpleCategory.isSemisimpleObject X)
  have h (i : ι) : P.simpleClassesEquiv S = SimpleClasses.classOf (T i).obj ↔
      S = SimpleClasses.classOf (T i) := by
    rw [← P.coe_simpleClassesEquiv_classOf (T i), Subtype.val_inj,
      P.simpleClassesEquiv.apply_eq_iff_eq]
  -- `P.ι.obj ∘ T` unfolds to `fun i ↦ (T i).obj`.
  have : HasBiproduct fun i ↦ (T i).obj := inferInstanceAs (HasBiproduct (P.ι.obj ∘ T))
  have e' : X.obj ≅ ⨁ fun i ↦ (T i).obj := P.ι.mapIso e ≪≫ P.ι.mapBiproduct T
  rw [simpleMultiplicities_eq_of_iso_biproduct T e,
    simpleMultiplicities_eq_of_iso_biproduct (fun i ↦ (T i).obj) e']
  simp only [sum_apply, Finsupp.single_apply, h]

end Abelian

end CategoryTheory.ObjectProperty
