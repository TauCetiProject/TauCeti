/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Map.Injective
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# First extension groups and an exact faithful right adjoint

Let `L ⊣ R` be an adjunction between abelian categories with `R` exact and faithful, for instance
pullback and pushforward of sheaves of modules along a closed immersion. The map
`Ext¹(X, Y) ⟶ Ext¹(R X, R Y)` is then injective when the unit is an isomorphism at `R X`. If the
unit is an isomorphism at `R Y` too, the image contains the class of every extension
`0 ⟶ R Y ⟶ E ⟶ R X ⟶ 0` for which the unit is an isomorphism at `E`. The functor `R` is not
assumed to be full.

## Main results

* `CategoryTheory.Adjunction.mapExt_one_injective_of_isIso_unit_app`: injectivity on `Ext¹`.
* `CategoryTheory.Adjunction.exists_mapExactFunctor_eq_extClass`: extensions in the image.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v u' v' w w'

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)

/-- If `R` reflects isomorphisms, the counit is an isomorphism at `X` as soon as the unit is an
isomorphism at `R X`. -/
theorem isIso_counit_app_of_isIso_unit_app [R.ReflectsIsomorphisms] (X : C)
    [IsIso (adj.unit.app (R.obj X))] : IsIso (adj.counit.app X) := by
  have : IsIso (R.map (adj.counit.app X)) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components X)
  exact isIso_of_reflects_iso _ R

/-- If the unit is an isomorphism at `R X`, every morphism `R X ⟶ R Y` is the image of a morphism
`X ⟶ Y`. -/
theorem map_surjective_of_isIso_unit_app [R.ReflectsIsomorphisms] (X Y : C)
    [IsIso (adj.unit.app (R.obj X))] : Function.Surjective (R.map : (X ⟶ Y) → _) := fun f ↦ by
  have := adj.isIso_counit_app_of_isIso_unit_app X
  exact ⟨inv (adj.counit.app X) ≫ L.map f ≫ adj.counit.app Y, by
    rw [R.map_comp, R.map_inv, IsIso.inv_comp_eq, R.map_comp]
    rw [← cancel_epi (adj.unit.app (R.obj X))]
    simp⟩

variable [Abelian C] [Abelian D] [HasExt.{w} C] [HasExt.{w'} D]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R] [R.Faithful]
include adj

/-- An exact faithful right adjoint `R` is injective on `Ext¹(X, Y)` if the unit is an
isomorphism at `R X`. -/
theorem mapExt_one_injective_of_isIso_unit_app (X Y : C) [IsIso (adj.unit.app (R.obj X))] :
    Function.Injective (R.mapExtAddHom.{w, w'} X Y 1) :=
  R.mapExt_one_injective_of_map_surjective X Y (fun E ↦ adj.map_surjective_of_isIso_unit_app X E)
    R.map_injective

/-- For an exact faithful right adjoint `R`, the class of an extension `0 ⟶ R Y ⟶ E ⟶ R X ⟶ 0` is
the image of a class in `Ext¹(X, Y)` if the unit is an isomorphism at `R Y` and at `E`. -/
theorem exists_mapExactFunctor_eq_extClass {X Y : C} {E : D} {f : R.obj Y ⟶ E} {g : E ⟶ R.obj X}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    [IsIso (adj.unit.app (R.obj Y))] [IsIso (adj.unit.app E)] :
    ∃ β : Ext.{w} X Y 1, β.mapExactFunctor R = hS.extClass := by
  -- `f` and `g` come from morphisms of `C` through the unit isomorphism `E ≅ R (L E)`
  obtain ⟨f', hf'⟩ := adj.map_surjective_of_isIso_unit_app Y (L.obj E) (f ≫ adj.unit.app E)
  obtain ⟨g', hg'⟩ : ∃ g' : L.obj E ⟶ X, adj.unit.app E ≫ R.map g' = g :=
    ⟨(adj.homEquiv _ _).symm g, by simp [← adj.homEquiv_unit]⟩
  let T : ShortComplex C := .mk f' g' (R.map_injective (by simp [hf', hg', w]))
  let e : ShortComplex.mk f g w ≅ T.map R := ShortComplex.isoMk (Iso.refl _)
    (asIso (adj.unit.app E)) (Iso.refl _) (by simp [T, hf']) (by simp [T, hg'])
  have hT : T.ShortExact :=
    ShortExact.reflects_shortExact_of_faithful R (ShortComplex.shortExact_of_iso e hS)
  refine ⟨hT.extClass, ?_⟩
  rw [Ext.mapExactFunctor_extClass]
  simpa [e] using (hS.extClass_naturality (hT.map_of_exact R) e.hom).symm

end CategoryTheory.Adjunction
