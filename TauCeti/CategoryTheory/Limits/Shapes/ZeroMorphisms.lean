/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Zero morphisms: induced maps on quotients and faithful functors

In a category with zero morphisms, a composite of two maps induced on quotients vanishes as soon as
the final quotient map kills the morphism inducing the first one.  This is the complex condition
for sequences of quotients such as `coker f ⟶ coker (f ≫ g) ⟶ coker g`.

A faithful functor between categories with zero morphisms reflects zero morphisms, even if it is not
assumed to preserve them (`CategoryTheory.Functor.eq_zero_of_map_eq_zero`). Mathlib's
`CategoryTheory.Functor.zero_of_map_zero` assumes that it does.

A faithful functor out of a category with zero morphisms reflects zero objects
(`CategoryTheory.Functor.isZero_of_isZero_obj`): if `F.obj X` is a zero object then `F` sends
`𝟙 X` and `0` to the same morphism, so `𝟙 X = 0`. This complements Mathlib's
`CategoryTheory.Limits.IsZero.of_full_of_faithful_of_isZero`, which asks for fullness instead of
zero morphisms in the source. If the functor also preserves zero morphisms, it preserves and
reflects zero objects (`CategoryTheory.Functor.isZero_obj_iff`). With Mathlib's lemma for the
functor and for its inverse, an equivalence preserves and reflects zero objects with no zero
morphisms at all (`CategoryTheory.Functor.isZero_obj_iff_of_isEquivalence`).

A contravariant functor, given as `F : C ⥤ Dᵒᵖ`, preserves zero morphisms also in the form
`F.leftOp : Cᵒᵖ ⥤ D` (`CategoryTheory.Functor.leftOp_preservesZeroMorphisms`).
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {Y Z Q₁ Q₂ Q₃ : C} {g : Y ⟶ Z}
  {π₁ : Y ⟶ Q₁} {π₂ : Z ⟶ Q₂} {π₃ : Z ⟶ Q₃} {u : Q₁ ⟶ Q₂} {v : Q₂ ⟶ Q₃}

/-- Let `u` and `v` be the maps induced by `g` and by the identity on the targets of `π₁`, `π₂` and
`π₃`, in the sense that `π₁ ≫ u = g ≫ π₂` and `π₂ ≫ v = π₃`. If `π₁` is an epimorphism and
`g ≫ π₃ = 0`, then `u ≫ v = 0`. -/
theorem comp_eq_zero_of_epi (hπ₁ : Epi π₁) (w₃ : g ≫ π₃ = 0) (hu : π₁ ≫ u = g ≫ π₂)
    (hv : π₂ ≫ v = π₃) : u ≫ v = 0 :=
  hπ₁.left_cancellation _ _ (by simp [reassoc_of% hu, hv, w₃])

end TauCeti

namespace CategoryTheory.Functor

universe v' u'

/-- A faithful functor reflects zero morphisms, even if it is not assumed to preserve them. -/
theorem eq_zero_of_map_eq_zero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] (F : C ⥤ D) [F.Faithful] {X Y : C}
    {f : X ⟶ Y} (h : F.map f = 0) : f = 0 := by
  have h0 : F.map (0 : X ⟶ X) ≫ F.map f = F.map 0 := by rw [← F.map_comp, zero_comp]
  exact F.map_injective (by rw [← h0, h, comp_zero])

/-- A faithful functor out of a category with zero morphisms reflects zero objects. -/
theorem isZero_of_isZero_obj {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) [F.Faithful] {X : C} (hX : IsZero (F.obj X)) :
    IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (F.map_injective (hX.eq_of_src _ _))

/-- A faithful functor preserving zero morphisms preserves and reflects zero objects. -/
@[simp]
theorem isZero_obj_iff {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.Faithful] [F.PreservesZeroMorphisms] (X : C) : IsZero (F.obj X) ↔ IsZero X :=
  ⟨F.isZero_of_isZero_obj, F.map_isZero⟩

/-- An equivalence of categories sends an object to a zero object exactly when it is one. Unlike
`CategoryTheory.Functor.isZero_obj_iff`, this asks for no zero morphisms. -/
@[simp]
theorem isZero_obj_iff_of_isEquivalence {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (F : C ⥤ D) [F.IsEquivalence] (X : C) : IsZero (F.obj X) ↔ IsZero X :=
  -- The inverted unit of `F.asEquivalence` at `X` is an isomorphism `F.inv.obj (F.obj X) ≅ X`: its
  -- type unfolds to that by the `rfl` lemmas `Functor.comp_obj`, `Functor.id_obj`,
  -- `Functor.asEquivalence_functor` and `Functor.asEquivalence_inverse`.
  ⟨IsZero.of_full_of_faithful_of_isZero F X, fun h ↦
    IsZero.of_full_of_faithful_of_isZero F.inv _ (h.of_iso (F.asEquivalence.unitIso.symm.app X))⟩

/-- If `F : C ⥤ Dᵒᵖ` preserves zero morphisms, then so does `F.leftOp : Cᵒᵖ ⥤ D`. -/
instance leftOp_preservesZeroMorphisms {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] (F : C ⥤ Dᵒᵖ)
    [F.PreservesZeroMorphisms] : F.leftOp.PreservesZeroMorphisms where
  map_zero _ _ := by simp

end CategoryTheory.Functor
