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
# Preservation of biproducts

This module provides binary biproduct preservation instances for composition and functors
preserving biproducts of shape `WalkingPair`. The latter instance also supplies preservation for
identities and equivalences. Preservation can be checked on a single bilimit bicone for each
pair, and `Functor.mapBiprod` respects composition and identities.
For two such functors with common codomain, `Functor.mapBiprodIso` combines isomorphisms
between their values on the summands into one between their values on the biproducts.
For a biproduct of a family, `Functor.map_ι_mapBiproduct_hom` computes `Functor.mapBiproduct` on
the images of the inclusions.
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

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E] [HasZeroMorphisms B]
    {F : C ⥤ B} {G : D ⥤ B} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {X Y : C} {X' Y' : D} [HasBinaryBiproduct X Y] [HasBinaryBiproduct X' Y']
    [PreservesBinaryBiproduct X Y F] [PreservesBinaryBiproduct X' Y' G]
    (g : F.obj X ≅ G.obj X') (h : F.obj Y ≅ G.obj Y')

/-- Transport two isomorphisms between functor values to the values on binary biproducts. -/
noncomputable def mapBiprodIso : F.obj (X ⊞ Y) ≅ G.obj (X' ⊞ Y') :=
  F.mapBiprod X Y ≪≫ biprod.mapIso g h ≪≫ (G.mapBiprod X' Y').symm

theorem mapBiprodIso_def :
    mapBiprodIso g h = F.mapBiprod X Y ≪≫ biprod.mapIso g h ≪≫ (G.mapBiprod X' Y').symm :=
  (rfl)

@[reassoc (attr := simp)]
theorem mapBiprodIso_hom_map_fst :
    (mapBiprodIso g h).hom ≫ G.map biprod.fst = F.map biprod.fst ≫ g.hom := by
  simp [mapBiprodIso]

@[reassoc (attr := simp)]
theorem mapBiprodIso_hom_map_snd :
    (mapBiprodIso g h).hom ≫ G.map biprod.snd = F.map biprod.snd ≫ h.hom := by
  simp [mapBiprodIso]

@[reassoc (attr := simp)]
theorem map_inl_mapBiprodIso_hom :
    F.map biprod.inl ≫ (mapBiprodIso g h).hom = g.hom ≫ G.map biprod.inl := by
  simp [mapBiprodIso]

@[reassoc (attr := simp)]
theorem map_inr_mapBiprodIso_hom :
    F.map biprod.inr ≫ (mapBiprodIso g h).hom = h.hom ≫ G.map biprod.inr := by
  simp [mapBiprodIso]

@[simp] theorem mapBiprodIso_refl :
    mapBiprodIso (Iso.refl (F.obj X)) (Iso.refl (F.obj Y)) = Iso.refl _ := by
  apply Iso.ext
  apply map_biprod_hom_ext <;> simp

@[simp] theorem mapBiprodIso_trans {H : E ⥤ B} [H.PreservesZeroMorphisms]
    {U V : E} [HasBinaryBiproduct U V] [PreservesBinaryBiproduct U V H]
    (g' : G.obj X' ≅ H.obj U) (h' : G.obj Y' ≅ H.obj V) :
    mapBiprodIso (g ≪≫ g') (h ≪≫ h') = mapBiprodIso g h ≪≫ mapBiprodIso g' h' := by
  apply Iso.ext
  apply map_biprod_hom_ext <;> simp

@[simp] theorem mapBiprodIso_symm :
    (mapBiprodIso g h).symm = mapBiprodIso g.symm h.symm := by
  apply Iso.ext
  simp [mapBiprodIso]

@[simp] theorem mapBiprodIso_mapIso {U V : C} [HasBinaryBiproduct U V]
    [PreservesBinaryBiproduct U V F] (e : X ≅ U) (f : Y ≅ V) :
    mapBiprodIso (F.mapIso e) (F.mapIso f) = F.mapIso (biprod.mapIso e f) := by
  apply Iso.ext
  rw [mapBiprodIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    Iso.comp_inv_eq]
  apply biprod.hom_ext <;> simp [← Functor.map_comp]

/-- The image of `mapBiprodIso g h` under a further functor `H` is the isomorphism between the
values of the composites with `H` that combines the images of `g` and `h`. -/
theorem mapIso_mapBiprodIso {A : Type*} [Category* A] [HasZeroMorphisms A] (H : B ⥤ A)
    [H.PreservesZeroMorphisms] [PreservesBinaryBiproduct X Y (F ⋙ H)]
    [PreservesBinaryBiproduct X' Y' (G ⋙ H)] :
    H.mapIso (mapBiprodIso g h) =
      mapBiprodIso (F := F ⋙ H) (G := G ⋙ H) (H.mapIso g) (H.mapIso h) := by
  refine Iso.ext (map_biprod_hom_ext (F := G ⋙ H) ?_ ?_)
  · rw [mapBiprodIso_hom_map_fst]
    simp only [Functor.mapIso_hom, Functor.comp_map, ← H.map_comp, mapBiprodIso_hom_map_fst]
  · rw [mapBiprodIso_hom_map_snd]
    simp only [Functor.mapIso_hom, Functor.comp_map, ← H.map_comp, mapBiprodIso_hom_map_snd]

@[reassoc (attr := simp)]
theorem mapBiprodIso_inv_map_fst :
    (mapBiprodIso g h).inv ≫ F.map biprod.fst = G.map biprod.fst ≫ g.inv := by
  rw [← Iso.symm_hom, mapBiprodIso_symm, mapBiprodIso_hom_map_fst, Iso.symm_hom]

@[reassoc (attr := simp)]
theorem mapBiprodIso_inv_map_snd :
    (mapBiprodIso g h).inv ≫ F.map biprod.snd = G.map biprod.snd ≫ h.inv := by
  rw [← Iso.symm_hom, mapBiprodIso_symm, mapBiprodIso_hom_map_snd, Iso.symm_hom]

@[reassoc (attr := simp)]
theorem map_inl_mapBiprodIso_inv :
    G.map biprod.inl ≫ (mapBiprodIso g h).inv = g.inv ≫ F.map biprod.inl := by
  rw [← Iso.symm_hom, mapBiprodIso_symm, map_inl_mapBiprodIso_hom, Iso.symm_hom]

@[reassoc (attr := simp)]
theorem map_inr_mapBiprodIso_inv :
    G.map biprod.inr ≫ (mapBiprodIso g h).inv = h.inv ≫ F.map biprod.inr := by
  rw [← Iso.symm_hom, mapBiprodIso_symm, map_inr_mapBiprodIso_hom, Iso.symm_hom]

/-- The comparison isomorphism `F.obj (⨁ f) ≅ ⨁ F.obj ∘ f` carries the image under `F` of the `i`-th
biproduct inclusion to the `i`-th biproduct inclusion. -/
@[reassoc]
theorem map_ι_mapBiproduct_hom (F : C ⥤ D) [F.PreservesZeroMorphisms] {J : Type*} (f : J → C)
    [HasBiproduct f] [PreservesBiproduct f F] (i : J) :
    F.map (biproduct.ι f i) ≫ (F.mapBiproduct f).hom = biproduct.ι (F.obj ∘ f) i := by
  rw [← Iso.eq_comp_inv, mapBiproduct_inv, biproduct.ι_desc]

end CategoryTheory.Functor
