/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.ObjectProperty.BiproductRetractClosure
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Semisimple.Basic

/-!
# Properties of objects of a finite semisimple category

In a finite semisimple category every monomorphism splits, so a property of objects closed under
retracts is closed under subobjects, and every object is a finite biproduct of simple objects.
Hence a property of objects that is closed under retracts and finite products is determined by the
simple objects it contains: it holds for an object exactly when it holds for each simple subobject
of that object.

If `P` is a property of semisimple objects in a preadditive category with kernels and finite
biproducts, then the simple retracts of finite biproducts of objects satisfying `P` are the simple
objects with a nonzero morphism to an object satisfying `P`.

## Main declarations

* `CategoryTheory.ObjectProperty.prop_iff_forall_simple_mono`: in a finite semisimple category, a
  property closed under retracts and finite products is detected on simple subobjects.
* `CategoryTheory.ObjectProperty.biproductRetractClosure_iff_of_simple`: in a preadditive category
  with kernels and finite biproducts, if every object satisfying `P` is semisimple, a simple object
  is in the biproduct-retract closure of `P` exactly when it has a nonzero morphism to an object
  satisfying `P`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti

universe v u

section Semisimple

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  (P : ObjectProperty C) [P.IsStableUnderRetracts] [P.IsClosedUnderFiniteProducts]

/-- In a finite semisimple category, a property of objects closed under retracts and finite
products holds for an object if and only if it holds for every simple subobject of it. -/
theorem prop_iff_forall_simple_mono {X : C} :
    P X ↔ ∀ (S : C) [Simple S] (f : S ⟶ X) [Mono f], P S := by
  refine ⟨fun hX S _ f _ ↦ ?_, fun h ↦ ?_⟩
  · have := P.isClosedUnderSubobjects_of_isStableUnderRetracts
    exact P.prop_of_mono f hX
  · -- `X` is a finite biproduct of simple objects, each of which is a subobject of `X`
    obtain ⟨ι, _, g, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp
      (IsFiniteSemisimpleCategory.isSemisimpleObject X)
    exact P.prop_of_iso e.symm
      (P.prop_of_isLimit_fan (biproduct.isLimit g) fun j ↦ h (g j) (biproduct.ι g j ≫ e.inv))

end Semisimple

/-- **Simple objects of a biproduct-retract closure.** In a preadditive category with kernels and
finite biproducts, let `P` be a property which only semisimple objects satisfy. A simple object is
in the biproduct-retract closure of `P` if and only if it has a nonzero morphism to an object
satisfying `P`. -/
theorem biproductRetractClosure_iff_of_simple {C : Type*} [Category* C] [Preadditive C]
    [HasKernels C] [HasFiniteBiproducts C] {P : ObjectProperty C} (hP : P ≤ IsSemisimpleObject)
    {S : C} [Simple S] : P.biproductRetractClosure S ↔ ∃ W, P W ∧ ∃ f : S ⟶ W, f ≠ 0 := by
  constructor
  · intro h
    obtain ⟨n, W, hW, ⟨r⟩⟩ := P.biproductRetractClosure_iff.1 h
    -- The inclusion of `S` into the biproduct is nonzero, so one of its components is.
    by_contra! h₀
    have hi : r.i = 0 := biproduct.hom_ext _ _ fun j ↦ by rw [h₀ _ (hW j) (r.i ≫ _), zero_comp]
    exact id_ne_zero S (by rw [← r.retract, hi, zero_comp])
  · rintro ⟨W, hW, f, hf⟩
    have := isSplitMono_of_nonzero_from_simple (hP _ hW) hf
    exact prop_of_retract _ ⟨f, retraction f, IsSplitMono.id f⟩
      (P.le_biproductRetractClosure _ hW)

end CategoryTheory.ObjectProperty
