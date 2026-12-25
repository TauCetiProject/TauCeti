/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Semisimple.Basic

/-!
# Properties of objects of a finite semisimple category

In a category in which every monomorphism splits, such as a finite semisimple category, a
property of objects closed under retracts is closed under subobjects.

In a finite semisimple category every object is moreover a finite biproduct of simple objects.
Hence a property of objects that is closed under retracts and finite products is determined by the
simple objects it contains: it holds for an object exactly when it holds for each simple subobject
of that object.

## Main declarations

* `CategoryTheory.ObjectProperty.isClosedUnderSubobjects_of_isStableUnderRetracts`: when
  monomorphisms split, closure under retracts gives closure under subobjects;
* `CategoryTheory.ObjectProperty.prop_iff_forall_simple_mono`: in a finite semisimple category, a
  property closed under retracts and finite products is detected on simple subobjects.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti

universe v u

/-- In a category in which every monomorphism splits, a property of objects closed under retracts
is closed under subobjects. -/
theorem isClosedUnderSubobjects_of_isStableUnderRetracts {C : Type u} [Category.{v} C]
    [SplitMonoCategory C] (P : ObjectProperty C) [P.IsStableUnderRetracts] :
    P.IsClosedUnderSubobjects where
  prop_of_mono f _ hX :=
    have := isSplitMono_of_mono f
    P.prop_of_retract ⟨f, retraction f, IsSplitMono.id f⟩ hX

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
    obtain ⟨ι, _, g, _, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    exact P.prop_of_iso e.symm
      (P.prop_of_isLimit_fan (biproduct.isLimit g) fun j ↦ h (g j) (biproduct.ι g j ≫ e.inv))

end CategoryTheory.ObjectProperty
