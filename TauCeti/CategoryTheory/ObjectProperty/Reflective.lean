/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Reflective object properties

Let `P` be a property of objects of a category with zero morphisms whose inclusion has a left
adjoint, the reflection. An object `X` with no nonzero map to an object satisfying `P` has zero
reflection (`CategoryTheory.ObjectProperty.isZero_ι_obj_reflector_obj_of_leftOrthogonal`): the
unit `X ⟶ ι(L X)` vanishes, and maps out of `ι(L X)` to objects satisfying `P` are determined by
their composite with it.

If `P` and `Q` are reflective and the reflection onto `Q` sends objects satisfying `P` to objects
satisfying `P`, then `P ⊓ Q` is reflective
(`CategoryTheory.ObjectProperty.isRightAdjoint_ι_inf`): the reflection of `X` onto `P ⊓ Q` is the
reflection onto `Q` of the reflection of `X` onto `P`. This builds reflections onto intersections
one property at a time, for instance derived completion along a finitely generated ideal from
derived completions along its generators.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

section Zero

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (P : ObjectProperty C) [Reflective P.ι]

/-- The reflection of an object that is left orthogonal to `P` is zero. -/
theorem isZero_ι_obj_reflector_obj_of_leftOrthogonal {X : C} (hX : P.leftOrthogonal X) :
    IsZero (P.ι.obj ((reflector P.ι).obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (unitCompPartialBijective X (P.ι.obj_mem_essImage ((reflector P.ι).obj X))).symm.injective
  rw [unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply, comp_zero]
  exact (Category.comp_id _).trans (hX _ ((reflector P.ι).obj X).property)

end Zero

section Inf

variable {C : Type*} [Category* C] (P Q : ObjectProperty C) [Reflective P.ι] [Reflective Q.ι]

/-- **Reflections onto an intersection.** If the reflection onto `Q` sends objects satisfying `P`
to objects satisfying `P`, then the inclusion of `P ⊓ Q` is a right adjoint. The reflection of `X`
onto `P ⊓ Q` is the reflection onto `Q` of the reflection of `X` onto `P`. -/
theorem isRightAdjoint_ι_inf (h : ∀ X, P X → P (Q.ι.obj ((reflector Q.ι).obj X))) :
    (P ⊓ Q).ι.IsRightAdjoint :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (G := (P ⊓ Q).ι)
    (F_obj := fun X ↦ ⟨Q.ι.obj ((reflector Q.ι).obj (P.ι.obj ((reflector P.ι).obj X))),
      h _ ((reflector P.ι).obj X).property, ((reflector Q.ι).obj _).property⟩)
    -- A map from the composite reflection to `N` corresponds to a map from the reflection onto
    -- `P`, and then to a map from `X`, by the universal properties of both reflections.
    (fun X N ↦ (fullyFaithfulι _).homEquiv.trans
      ((unitCompPartialBijective _ (Q.ι.obj_mem_essImage ⟨N.obj, N.property.2⟩)).symm.trans
        (unitCompPartialBijective X (P.ι.obj_mem_essImage ⟨N.obj, N.property.1⟩)).symm))
    (fun X N N' g f ↦ by
      simp only [Equiv.trans_apply]
      rw [unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply,
        unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply]
      simp only [Functor.FullyFaithful.homEquiv_apply, ι_map, FullSubcategory.comp_hom,
        Category.assoc])⟩⟩

end Inf

end CategoryTheory.ObjectProperty
