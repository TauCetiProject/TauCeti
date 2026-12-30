/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.InducedCategory
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration.Examples
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

/-!
# The mapping cylinder and the mapping path category of a functor

Every functor `F : C ⥤ D` factors strictly in two ways:

* through its mapping cylinder `F.MappingCylinder`, whose objects are those of `C` and of `D` and
  whose morphisms are the morphisms of `D` between the images, as a functor that is injective on
  objects followed by an equivalence that is surjective on objects;
* through its mapping path category, the categorical pullback of `F` and `𝟭 D`, whose objects are
  triples of an object `c` of `C`, an object `d` of `D` and an isomorphism `F.obj c ≅ d`, as the
  equivalence `F.mappingPathInclusion`, which is injective on objects, followed by the second
  projection, which is an isofibration
  (`CategoryTheory.Limits.CategoricalPullback.isIsofibration_π₂`).

The functors defined here are exposed, since the statements on their values on morphisms do not
type-check without their values on objects.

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
@[simp] theorem inclusion_comp_projection : inclusion F ⋙ projection F = F := rfl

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

open Limits

/-- The inclusion of the source of a functor `F : C ⥤ D` in its mapping path category, the
categorical pullback of `F` and `𝟭 D`: it sends `c` to `c` and `F.obj c` with the identity. -/
@[expose] def mappingPathInclusion : C ⥤ CategoricalPullback F (𝟭 D) :=
  CategoricalPullback.patchingFunctor (F.leftUnitor ≪≫ F.rightUnitor.symm)

@[simp] theorem mappingPathInclusion_obj_fst (c : C) : (F.mappingPathInclusion.obj c).fst = c := rfl

@[simp] theorem mappingPathInclusion_obj_snd (c : C) :
    (F.mappingPathInclusion.obj c).snd = F.obj c := rfl

@[simp] theorem mappingPathInclusion_obj_iso (c : C) :
    (F.mappingPathInclusion.obj c).iso = Iso.refl (F.obj c) :=
  Iso.ext (Category.comp_id _)

@[simp] theorem mappingPathInclusion_map_fst {X Y : C} (f : X ⟶ Y) :
    (F.mappingPathInclusion.map f).fst = f := rfl

@[simp] theorem mappingPathInclusion_map_snd {X Y : C} (f : X ⟶ Y) :
    (F.mappingPathInclusion.map f).snd = F.map f := rfl

/-- The inclusion in the mapping path category is a section of the first projection. -/
@[simp] theorem mappingPathInclusion_comp_π₁ :
    F.mappingPathInclusion ⋙ CategoricalPullback.π₁ F (𝟭 D) = 𝟭 C := rfl

/-- A functor is the inclusion in its mapping path category followed by the second projection. -/
@[simp] theorem mappingPathInclusion_comp_π₂ :
    F.mappingPathInclusion ⋙ CategoricalPullback.π₂ F (𝟭 D) = F := rfl

/-- The inclusion in the mapping path category is injective on objects. -/
theorem mappingPathInclusion_obj_injective : Function.Injective F.mappingPathInclusion.obj :=
  fun _ _ h ↦ congrArg CategoricalPullback.fst h

/-- The inclusion in the mapping path category is an equivalence of categories. -/
instance isEquivalence_mappingPathInclusion : F.mappingPathInclusion.IsEquivalence :=
  have : (F.mappingPathInclusion ⋙ CategoricalPullback.π₁ F (𝟭 D)).IsEquivalence := by
    rw [mappingPathInclusion_comp_π₁]
    infer_instance
  isEquivalence_of_comp_right _ (CategoricalPullback.π₁ F (𝟭 D))

end CategoryTheory.Functor
