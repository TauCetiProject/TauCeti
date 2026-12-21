/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Preservation of binary biproducts

This module provides binary biproduct preservation instances for composition and functors
preserving biproducts of shape `WalkingPair`. The latter instance also supplies preservation for
identities and equivalences.
-/

public section

namespace CategoryTheory.Limits

attribute [instance 50] preservesBinaryBiproducts_of_preservesBiproducts

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E]

/-- The composite of functors preserving binary biproducts preserves binary biproducts. -/
instance (priority := 100) preservesBinaryBiproducts_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesBinaryBiproducts F] [PreservesBinaryBiproducts G] :
    PreservesBinaryBiproducts (F ⋙ G) where
  preserves := { preserves := fun hb =>
    ⟨isBinaryBilimitOfPreserves G (isBinaryBilimitOfPreserves F hb)⟩ }

/-- The binary biproduct comparison for a composite is the composite of the two comparisons. -/
@[simp] theorem _root_.CategoryTheory.Functor.mapBiprod_comp_iso (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesBinaryBiproducts F] [PreservesBinaryBiproducts G]
    (x y : C) [HasBinaryBiproduct x y] [HasBinaryBiproduct (F.obj x) (F.obj y)] :
    (F ⋙ G).mapBiprod x y = G.mapIso (F.mapBiprod x y) ≪≫ G.mapBiprod (F.obj x) (F.obj y) := by
  symm
  apply Iso.ext
  rw [Iso.trans_hom, Functor.mapIso_hom, F.mapBiprod_hom, biprod.map_lift_mapBiprod,
    Functor.mapBiprod_hom]
  -- Both lifts use the maps of the projections under the composite functor.
  rfl

/-- The identity functor's binary biproduct comparison is the identity isomorphism. -/
@[simp] theorem _root_.CategoryTheory.Functor.mapBiprod_id (x y : C) [HasBinaryBiproduct x y] :
    (𝟭 C).mapBiprod x y = Iso.refl (x ⊞ y) := by
  apply Iso.ext
  apply biprod.hom_ext
  · rw [Functor.mapBiprod_hom, Functor.id_map, biprod.lift_fst, Iso.refl_hom]
    exact (Category.id_comp _).symm
  · rw [Functor.mapBiprod_hom, Functor.id_map, biprod.lift_snd, Iso.refl_hom]
    exact (Category.id_comp _).symm

end CategoryTheory.Limits
