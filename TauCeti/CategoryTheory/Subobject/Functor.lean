/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Subobjects and chain conditions along a conservative functor

A functor `F : C ⥤ D` that preserves monomorphisms sends a subobject `B` of `X` to the subobject of
`F.obj X` represented by the image of the inclusion of `B`. If `F` also reflects isomorphisms, for
instance if it forgets a grading or another additional structure, this map is strictly monotone.
Hence `X` satisfies the ascending (descending) chain condition on subobjects as soon as `F.obj X`
does.

For an equivalence of categories the map is an order isomorphism, and both implications are
equivalences; see `CategoryTheory.Equivalence.subobjectOrderIso`.

## Main results

* `CategoryTheory.Functor.subobjectMk_map_arrow_strictMono`: a functor that preserves monomorphisms
  and reflects isomorphisms is strictly monotone on subobjects.
* `CategoryTheory.Functor.isNoetherianObject_of_obj` and
  `CategoryTheory.Functor.isArtinianObject_of_obj`: such a functor reflects Noetherian and Artinian
  objects.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.PreservesMonomorphisms]
  [F.ReflectsIsomorphisms] (X : C)

/-- A functor that preserves monomorphisms and reflects isomorphisms is strictly monotone on
subobjects. -/
theorem subobjectMk_map_arrow_strictMono :
    StrictMono fun B : Subobject X ↦ Subobject.mk (F.map B.arrow) := by
  intro B B' h
  have hcomp : F.map (Subobject.ofLE B B' h.le) ≫ F.map B'.arrow = F.map B.arrow := by
    rw [← F.map_comp, Subobject.ofLE_arrow]
  refine Subobject.mk_lt_mk_of_comm _ hcomp fun _ ↦ h.not_ge ?_
  -- `F` maps the inclusion `B ⟶ B'` to an isomorphism, so it is one.
  have := isIso_of_reflects_iso (Subobject.ofLE B B' h.le) F
  exact Subobject.le_of_comm (CategoryTheory.inv (Subobject.ofLE B B' h.le)) (by simp)

/-- A functor that preserves monomorphisms and reflects isomorphisms reflects Noetherian objects. -/
theorem isNoetherianObject_of_obj [IsNoetherianObject (F.obj X)] : IsNoetherianObject X :=
  ⟨(F.subobjectMk_map_arrow_strictMono X).wellFoundedGT⟩

/-- A functor that preserves monomorphisms and reflects isomorphisms reflects Artinian objects. -/
theorem isArtinianObject_of_obj [IsArtinianObject (F.obj X)] : IsArtinianObject X :=
  ⟨(F.subobjectMk_map_arrow_strictMono X).wellFoundedLT⟩

end CategoryTheory.Functor
