/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import TauCeti.CategoryTheory.Retract.Basic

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
* `CategoryTheory.ObjectProperty.prop_retractClosure_map_obj_iff`: for `F` fully faithful and `P`
  stable under retracts, `F.obj X` is a retract of an object of `P.map F` exactly when `X` lies in
  `P`.
* `CategoryTheory.ObjectProperty.map_id`, `CategoryTheory.ObjectProperty.map_comp`: the essential
  images under an identity functor and under a composite.
* `CategoryTheory.ObjectProperty.map_sup`: the essential image of a union of classes.
* `CategoryTheory.ObjectProperty.map_congr`: functors with isomorphic values on the objects of `P`
  have the same essential image of `P`.
* `CategoryTheory.ObjectProperty.prop_map_ι_iff`: the essential image under the inclusion of a full
  subcategory which is closed under isomorphisms.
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

/-- For a fully faithful functor `F` and a property `P` stable under retracts, the object `F.obj X`
is a retract of an object in the essential image of `P` exactly when `X` lies in `P`. -/
@[simp]
theorem prop_retractClosure_map_obj_iff [P.IsStableUnderRetracts] (F : C ⥤ D) [F.Full]
    [F.Faithful] {X : C} : (P.map F).retractClosure (F.obj X) ↔ P X :=
  ⟨fun ⟨_, ⟨_, hY, ⟨i⟩⟩, ⟨r⟩⟩ ↦ P.prop_of_retract
    ((Functor.FullyFaithful.ofFullyFaithful F).preimageRetract (r.trans i.symm.retract)) hY,
    fun hX ↦ le_retractClosure _ _ (P.prop_map_obj F hX)⟩

/-- The essential image of an isomorphism-invariant property under the identity functor is the
property itself. -/
@[simp]
theorem map_id [P.IsClosedUnderIsomorphisms] : P.map (𝟭 C) = P := by
  ext X
  rw [← P.prop_map_obj_iff (𝟭 C), Functor.id_obj]

/-- The essential image under a composite is the essential image of the essential image. -/
@[simp]
theorem map_comp (F : C ⥤ D) (G : D ⥤ E) : P.map (F ⋙ G) = (P.map F).map G := by
  ext Z
  simp only [prop_map_iff, Functor.comp_obj]
  exact ⟨fun ⟨X, hX, e⟩ ↦ ⟨F.obj X, ⟨X, hX, ⟨Iso.refl _⟩⟩, e⟩,
    fun ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨e'⟩⟩ ↦ ⟨X, hX, ⟨G.mapIso e ≪≫ e'⟩⟩⟩

/-- The essential image of the union of two classes of objects is the union of the essential
images. -/
@[simp]
protected theorem map_sup (Q : ObjectProperty C) (F : C ⥤ D) :
    (P ⊔ Q).map F = P.map F ⊔ Q.map F := by
  ext Y
  simp only [prop_map_iff, Pi.sup_apply, sup_Prop_eq, or_and_right, exists_or]

/-- Functors with isomorphic values on the objects of `P`, such as isomorphic functors, have the
same essential image of `P`. -/
theorem map_congr {F G : C ⥤ D} (h : ∀ X, P X → Nonempty (F.obj X ≅ G.obj X)) :
    P.map F = P.map G := by
  ext Y
  exact ⟨fun ⟨X, hX, ⟨e⟩⟩ ↦ ⟨X, hX, (h X hX).map fun i ↦ i.symm ≪≫ e⟩,
    fun ⟨X, hX, ⟨e⟩⟩ ↦ ⟨X, hX, (h X hX).map fun i ↦ i ≪≫ e⟩⟩

section FullSubcategory

variable {P} {Q : ObjectProperty P.FullSubcategory}

/-- Let `P.FullSubcategory` be a full subcategory which is closed under isomorphisms, and let `Q` be
an isomorphism-invariant property of its objects. An object `X` of the ambient category lies in the
essential image of `Q` under the inclusion exactly when `X` belongs to the full subcategory and
satisfies `Q` there. -/
theorem prop_map_ι_iff [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms] {X : C} :
    Q.map P.ι X ↔ ∃ h : P X, Q ⟨X, h⟩ :=
  ⟨fun ⟨Y, hY, ⟨e⟩⟩ ↦ ⟨P.prop_of_iso e Y.property, Q.prop_of_iso (P.isoMk e) hY⟩,
    fun ⟨_, hX⟩ ↦ Q.prop_map_obj P.ι hX⟩

/-- If a full subcategory is stable under retracts, and so is a property of its objects, then the
essential image of the property under the inclusion is stable under retracts. -/
instance isStableUnderRetracts_map_ι [P.IsStableUnderRetracts] [Q.IsStableUnderRetracts] :
    (Q.map P.ι).IsStableUnderRetracts where
  of_retract r hY := by
    obtain ⟨h, hY⟩ := prop_map_ι_iff.mp hY
    exact prop_map_ι_iff.mpr ⟨P.prop_of_retract r h, Q.prop_of_retract (Y := ⟨_, h⟩)
      (P.fullyFaithfulι.preimageRetract r) hY⟩

end FullSubcategory

end CategoryTheory.ObjectProperty
