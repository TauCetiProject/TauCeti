/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Preservation of binary biproducts

This module provides binary biproduct preservation instances for composition and functors
preserving biproducts of shape `WalkingPair`. The latter instance also supplies preservation for
identities and equivalences. Preservation can be checked on a single bilimit bicone for each
pair, and `Functor.mapBiprod` respects composition and identities.
-/

public section

namespace CategoryTheory.Limits

attribute [instance 50] preservesBinaryBiproducts_of_preservesBiproducts

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E]

/-- Preservation can be checked on a single bilimit bicone for the given pair. -/
theorem preservesBinaryBiproduct_of_mapBinaryBicone {x y : C} (F : C ⥤ D)
    [F.PreservesZeroMorphisms] {b : BinaryBicone x y} (hb : b.IsBilimit)
    (h : (F.mapBinaryBicone b).IsBilimit) : PreservesBinaryBiproduct x y F := by
  let : PreservesLimit (pair x y) F := preservesLimit_of_preserves_limit_cone hb.isLimit
    ((isLimitMapConeBinaryFanEquiv F b.fst b.snd).symm h.isLimit)
  let : PreservesColimit (pair x y) F := preservesColimit_of_preserves_colimit_cocone hb.isColimit
    ((isColimitMapCoconeBinaryCofanEquiv F b.inl b.inr).symm h.isColimit)
  exact ⟨fun {c} hc ↦ ⟨⟨mapIsLimitOfPreservesOfIsLimit F c.fst c.snd hc.isLimit,
    mapIsColimitOfPreservesOfIsColimit F c.inl c.inr hc.isColimit⟩⟩⟩

instance (priority := 100) preservesBinaryBiproduct_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (x y : C)
    [PreservesBinaryBiproduct x y F] [PreservesBinaryBiproduct (F.obj x) (F.obj y) G] :
    PreservesBinaryBiproduct x y (F ⋙ G) where
  preserves hb := ⟨isBinaryBilimitOfPreserves G (isBinaryBilimitOfPreserves F hb)⟩

/-- The composite of functors preserving binary biproducts preserves binary biproducts. -/
instance (priority := 100) preservesBinaryBiproducts_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesBinaryBiproducts F] [PreservesBinaryBiproducts G] :
    PreservesBinaryBiproducts (F ⋙ G) where
  preserves := by infer_instance

/-- The binary biproduct comparison for a composite is the composite of the two comparisons. -/
@[simp] theorem _root_.CategoryTheory.Functor.mapBiprod_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (x y : C) [HasBinaryBiproduct x y]
    [PreservesBinaryBiproduct x y F] [PreservesBinaryBiproduct (F.obj x) (F.obj y) G] :
    (F ⋙ G).mapBiprod x y = G.mapIso (F.mapBiprod x y) ≪≫ G.mapBiprod (F.obj x) (F.obj y) := by
  symm
  apply Iso.ext
  rw [Iso.trans_hom, Functor.mapIso_hom, F.mapBiprod_hom, biprod.map_lift_mapBiprod,
    Functor.mapBiprod_hom]
  -- Both lifts use the maps of the projections under the composite functor.
  rfl

/-- Equal functors have equal binary biproduct comparisons after transporting their endpoints. -/
theorem _root_.CategoryTheory.Functor.mapBiprod_congr {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (h : F = G)
    (x y : C) [HasBinaryBiproduct x y]
    [PreservesBinaryBiproduct x y F] [PreservesBinaryBiproduct x y G] :
    HEq (F.mapBiprod x y) (G.mapBiprod x y) := by
  subst G
  exact HEq.rfl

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
