/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.InducedCategory
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration

/-!
# The mapping cylinder and the mapping path category of a functor

Every functor `F : C ⥤ D` factors strictly in two ways:

* through its mapping cylinder `F.MappingCylinder`, whose objects are those of `C` and of `D` and
  whose morphisms are the morphisms of `D` between the images, as a functor that is injective on
  objects followed by an equivalence that is surjective on objects;
* through its mapping path category `F.MappingPath`, whose objects are triples of an object `c`
  of `C`, an object `d` of `D` and an isomorphism `F.obj c ≅ d`, and whose morphisms are the
  morphisms of `C`, as an equivalence that is injective on objects followed by an isofibration.

The functors in these factorizations are exposed, since the statements on their values on morphisms
do not type-check without their values on objects.

## References

* Charles Rezk, *A model category for categories*, proof of Theorem 3.1.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D)

/-- The mapping cylinder of a functor `F : C ⥤ D`: the objects are those of `C` and of `D`, and the
morphisms are the morphisms of `D` between the images of the objects under `F` and the identity. -/
abbrev MappingCylinder :=
  InducedCategory D (Sum.elim F.obj id)

namespace MappingCylinder

/-- The inclusion of the source of a functor in its mapping cylinder. -/
@[expose] def inclusion : C ⥤ F.MappingCylinder where
  obj c := .inl c
  map f := InducedCategory.homMk (F.map f)
  map_id X := InducedCategory.hom_ext (F.map_id X)
  map_comp f g := InducedCategory.hom_ext (F.map_comp f g)

/-- The projection of the mapping cylinder of a functor to its target. -/
@[expose] def projection : F.MappingCylinder ⥤ D :=
  inducedFunctor _

@[simp] theorem inclusion_obj (c : C) : (inclusion F).obj c = .inl c := rfl

@[simp] theorem inclusion_map_hom {X Y : C} (f : X ⟶ Y) :
    ((inclusion F).map f).hom = F.map f := rfl

@[simp] theorem projection_obj_inl (c : C) : (projection F).obj (.inl c) = F.obj c := rfl

@[simp] theorem projection_obj_inr (d : D) : (projection F).obj (.inr d) = d := rfl

@[simp] theorem projection_map {X Y : F.MappingCylinder} (f : X ⟶ Y) :
    (projection F).map f = f.hom := rfl

/-- A functor is the inclusion in its mapping cylinder followed by the projection. -/
theorem inclusion_comp_projection : inclusion F ⋙ projection F = F := rfl

/-- The inclusion in the mapping cylinder is injective on objects. -/
theorem inclusion_obj_injective : Function.Injective (inclusion F).obj :=
  Sum.inl_injective

/-- The projection of the mapping cylinder is surjective on objects. -/
theorem projection_obj_surjective : Function.Surjective (projection F).obj :=
  fun d ↦ ⟨.inr d, projection_obj_inr F d⟩

/-- The projection of the mapping cylinder is full. -/
instance full_projection : (projection F).Full := by
  unfold projection
  infer_instance

/-- The projection of the mapping cylinder is faithful. -/
instance faithful_projection : (projection F).Faithful := by
  unfold projection
  infer_instance

/-- The projection of the mapping cylinder is essentially surjective. -/
instance essSurj_projection : (projection F).EssSurj :=
  essSurj_of_surj (projection_obj_surjective F)

/-- The projection of the mapping cylinder is an equivalence of categories. -/
instance isEquivalence_projection : (projection F).IsEquivalence where

/-- The projection of the mapping cylinder is an isofibration. -/
instance isIsofibration_projection : (projection F).IsIsofibration :=
  IsIsofibration.of_obj_surjective _ (projection_obj_surjective F)

end MappingCylinder

/-- An object of the mapping path category of a functor `F : C ⥤ D`: an object of `C`, an object of
`D`, and an isomorphism from the image of the first to the second. -/
structure MappingPathObject where
  /-- The object of the source category. -/
  source : C
  /-- The object of the target category. -/
  target : D
  /-- The isomorphism from the image of `source` to `target`. -/
  iso : F.obj source ≅ target

/-- The mapping path category of a functor `F : C ⥤ D`: the objects are isomorphisms
`F.obj c ≅ d`, and the morphisms are the morphisms of `C` between the source objects. -/
abbrev MappingPath :=
  InducedCategory C (MappingPathObject.source (F := F))

namespace MappingPath

/-- The inclusion of the source of a functor in its mapping path category, by identities. -/
@[expose] def inclusion : C ⥤ F.MappingPath where
  obj c := ⟨c, F.obj c, Iso.refl _⟩
  map f := InducedCategory.homMk f

/-- The projection of the mapping path category of a functor to its target. -/
@[expose] def projection : F.MappingPath ⥤ D :=
  (inducedFunctor MappingPathObject.source ⋙ F).copyObj
    (fun X ↦ X.target) (fun X ↦ X.iso)

@[simp] theorem inclusion_obj (c : C) : (inclusion F).obj c = ⟨c, F.obj c, Iso.refl _⟩ := rfl

@[simp] theorem inclusion_map_hom {X Y : C} (f : X ⟶ Y) :
    ((inclusion F).map f).hom = f := rfl

@[simp] theorem projection_obj (X : F.MappingPath) : (projection F).obj X = X.target := rfl

@[simp] theorem projection_map {X Y : F.MappingPath} (f : X ⟶ Y) :
    (projection F).map f = X.iso.inv ≫ F.map f.hom ≫ Y.iso.hom := rfl

/-- A functor is the inclusion in its mapping path category followed by the projection. -/
theorem inclusion_comp_projection : inclusion F ⋙ projection F = F :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq
    -- The inclusion takes `f` to `f`, and the isomorphisms at its ends are identities.
    ((Category.id_comp _).trans (Category.comp_id (F.map f)))

/-- The inclusion in the mapping path category is injective on objects. -/
theorem inclusion_obj_injective : Function.Injective (inclusion F).obj :=
  fun _ _ h ↦ congrArg MappingPathObject.source h

/-- The inclusion in the mapping path category is full. -/
instance full_inclusion : (inclusion F).Full where
  map_surjective f := ⟨f.hom, InducedCategory.hom_ext rfl⟩

/-- The inclusion in the mapping path category is faithful. -/
instance faithful_inclusion : (inclusion F).Faithful where
  map_injective h := congrArg InducedCategory.Hom.hom h

/-- The inclusion in the mapping path category is essentially surjective. -/
instance essSurj_inclusion : (inclusion F).EssSurj where
  mem_essImage X := ⟨X.source, ⟨InducedCategory.isoMk (Iso.refl X.source)⟩⟩

/-- The inclusion in the mapping path category is an equivalence of categories. -/
instance isEquivalence_inclusion : (inclusion F).IsEquivalence where

/-- The projection of the mapping path category is an isofibration. -/
instance isIsofibration_projection : (projection F).IsIsofibration := by
  apply IsIsofibration.of_exists_iso_lift_dom
  intro X S e
  let Y : F.MappingPath := ⟨X.source, S, X.iso ≪≫ e⟩
  refine ⟨Y, InducedCategory.isoMk (Iso.refl X.source), isHomLift_iff_map_eq.mpr ?_⟩
  -- The projection sends this isomorphism to `X.iso.inv ≫ F.map (𝟙 _) ≫ X.iso.hom ≫ e.hom`.
  change X.iso.inv ≫ F.map (𝟙 X.source) ≫ X.iso.hom ≫ e.hom = e.hom
  rw [F.map_id, Category.id_comp]
  exact X.iso.inv_hom_id_assoc e.hom

end MappingPath

end CategoryTheory.Functor
