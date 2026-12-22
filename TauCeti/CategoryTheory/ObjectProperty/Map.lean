/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Essential images of object properties

Let `P` be a property of objects of a category `C`. Mathlib's `CategoryTheory.ObjectProperty.map`
is its essential image `P.map F` under a functor `F : C ⥤ D`: the objects isomorphic to `F.obj X`
for some `X` in `P`. This file computes it for identity functors, composites and isomorphic
functors, in analogy with `CategoryTheory.MorphismProperty.map_id`,
`CategoryTheory.MorphismProperty.map_map` and `CategoryTheory.MorphismProperty.map_eq_of_iso`, and
finds which values of a fully faithful functor it contains.

## Main results

* `CategoryTheory.ObjectProperty.prop_map_obj_iff`: for `F` fully faithful and `P` closed under
  isomorphisms, `F.obj X` lies in `P.map F` exactly when `X` lies in `P`.
* `CategoryTheory.ObjectProperty.map_id`, `CategoryTheory.ObjectProperty.map_map`: the essential
  images under an identity functor and under a composite.
* `CategoryTheory.ObjectProperty.map_congr`: functors with isomorphic values on the objects of `P`
  have the same essential image of `P`.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (P : ObjectProperty C)

/-- For a fully faithful functor `F` and an isomorphism-invariant property `P`, the object `F.obj X`
lies in the essential image of `P` exactly when `X` lies in `P`. -/
@[simp]
theorem prop_map_obj_iff [P.IsClosedUnderIsomorphisms] (F : C ⥤ D) [F.Full] [F.Faithful] {X : C} :
    P.map F (F.obj X) ↔ P X :=
  ⟨fun ⟨_, hY, ⟨e⟩⟩ ↦ P.prop_of_iso (F.preimageIso e) hY, P.prop_map_obj F⟩

/-- The essential image of an isomorphism-invariant property under the identity functor is the
property itself. -/
@[simp]
theorem map_id [P.IsClosedUnderIsomorphisms] : P.map (𝟭 C) = P := by
  ext X
  have h := P.prop_map_obj_iff (𝟭 C) (X := X)
  rwa [Functor.id_obj] at h

/-- The essential image of an essential image is the essential image under the composite. -/
@[simp]
theorem map_map (F : C ⥤ D) (G : D ⥤ E) : (P.map F).map G = P.map (F ⋙ G) := by
  ext Z
  simp only [prop_map_iff, Functor.comp_obj]
  exact ⟨fun ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨e'⟩⟩ ↦ ⟨X, hX, ⟨G.mapIso e ≪≫ e'⟩⟩,
    fun ⟨X, hX, e⟩ ↦ ⟨F.obj X, ⟨X, hX, ⟨Iso.refl _⟩⟩, e⟩⟩

/-- Functors with isomorphic values on the objects of `P`, such as isomorphic functors, have the
same essential image of `P`. -/
theorem map_congr {F G : C ⥤ D} (h : ∀ X, P X → Nonempty (F.obj X ≅ G.obj X)) :
    P.map F = P.map G := by
  ext Y
  exact ⟨fun ⟨X, hX, ⟨e⟩⟩ ↦ ⟨X, hX, (h X hX).map fun i ↦ i.symm ≪≫ e⟩,
    fun ⟨X, hX, ⟨e⟩⟩ ↦ ⟨X, hX, (h X hX).map fun i ↦ i ≪≫ e⟩⟩

end CategoryTheory.ObjectProperty
