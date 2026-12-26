/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionClass

/-!
# Right mapping spaces as a bifunctor on homotopy categories

The values are spaces up to homotopy. Precomposition is contravariant in the
source, postcomposition is covariant in the target, and the two actions commute.
-/

public section

open CategoryTheory Opposite Simplicial TauCeti

universe u

namespace SSet.rightMappingSpace

open HomotopyCategory TauCeti.SimplicialHomotopyCategory

variable {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}

/-- Precomposition by a morphism in the homotopy category, with values in
the homotopy category of spaces. -/
noncomputable def precompClass (z : X _⦋0⦌) (f : mk x ⟶ mk y) :
    of (space y z) ⟶ of (space x z) :=
  SpacesΔ.homotopyClass (precomp z (homMk_surjective f).choose)

theorem precompClass_homMk (z : X _⦋0⦌) (e : Edge x y) :
    precompClass z (homMk e) = SpacesΔ.homotopyClass
      (A := space y z) (B := space x z) (precomp z e) :=
  SpacesΔ.homotopyClass_eq_iff.2
    (homotopy_precomp_of_homMk_eq (homMk_surjective (homMk e)).choose_spec)

@[simp]
theorem precompClass_id (z x : X _⦋0⦌) : precompClass z (𝟙 (mk x)) = 𝟙 _ := by
  rw [← homMk_id, precompClass_homMk, ← SpacesΔ.homotopyClass_id]
  exact SpacesΔ.homotopyClass_eq_iff.2 (homotopy_precomp_id z x)

@[simp]
theorem precompClass_comp (z : X _⦋0⦌) {w : X _⦋0⦌} (f : mk x ⟶ mk y) (g : mk y ⟶ mk w) :
    precompClass z (f ≫ g) = precompClass z g ≫ precompClass z f := by
  obtain ⟨a, rfl⟩ := homMk_surjective f
  obtain ⟨b, rfl⟩ := homMk_surjective g
  obtain ⟨c, hc⟩ := homMk_surjective (homMk a ≫ homMk b)
  obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hc.symm
  rw [← hc, precompClass_homMk, precompClass_homMk, precompClass_homMk,
    ← SpacesΔ.homotopyClass_comp]
  exact (SpacesΔ.homotopyClass_eq_iff.2 (homotopy_precomp_comp z t)).symm

/-- The two actions on mapping spaces commute. -/
theorem postcompClass_precompClass {w : X _⦋0⦌} (f : mk x ⟶ mk y) (g : mk z ⟶ mk w) :
    postcompClass y g ≫ precompClass w f = precompClass z f ≫ postcompClass x g := by
  obtain ⟨e, rfl⟩ := homMk_surjective f
  rw [precompClass_homMk, precompClass_homMk, postcompClass_precomp]

/-- The homotopy category of spaces valued mapping bifunctor of a quasicategory. -/
@[expose]
noncomputable def bifunctor (X : SSet.{u}) [X.Quasicategory] :
    X.HomotopyCategoryᵒᵖ ⥤ X.HomotopyCategory ⥤ SimplicialHomotopyCategory SpacesΔ.{u} where
  obj a :=
    { obj b := of (space (objEquiv a.unop) (objEquiv b))
      map {b c} g := postcompClass (objEquiv a.unop) (y := objEquiv b) (z := objEquiv c) g
      map_id b := postcompClass_id _ (objEquiv b)
      map_comp _ _ := postcompClass_comp _ _ _ }
  map {a b} f :=
    { app c := precompClass (objEquiv c) (x := objEquiv b.unop) (y := objEquiv a.unop) f.unop
      naturality _ _ _ := postcompClass_precompClass _ _ }
  map_id _ := by ext; exact precompClass_id _ _
  map_comp _ _ := by ext; exact precompClass_comp _ _ _


theorem isIso_precompClass_iff (z : X _⦋0⦌) (e : Edge x y) :
    IsIso (precompClass z (homMk e)) ↔ IsWeakHomotopyEquivalence (precomp z e) := by
  rw [precompClass_homMk, SpacesΔ.isIso_homotopyClass_iff]

instance (z : X _⦋0⦌) (f : mk x ⟶ mk y) [IsIso f] : IsIso (precompClass z f) :=
  ⟨precompClass z (inv f), by rw [← precompClass_comp, IsIso.inv_hom_id, precompClass_id],
    by rw [← precompClass_comp, IsIso.hom_inv_id, precompClass_id]⟩

instance (z : X _⦋0⦌) (f : mk x ⟶ mk y) [IsIso f] : IsIso (postcompClass z f) :=
  ⟨postcompClass z (inv f), by rw [← postcompClass_comp, IsIso.hom_inv_id, postcompClass_id],
    by rw [← postcompClass_comp, IsIso.inv_hom_id, postcompClass_id]⟩

variable {Y : SSet.{u}} [Y.Quasicategory]

/-- The induced morphism in the homotopy category of spaces. -/
noncomputable def mapClass (x z : X _⦋0⦌) (F : X ⟶ Y) :
    of (space x z) ⟶ of (space (F.app _ x) (F.app _ z)) :=
  SpacesΔ.homotopyClass (map x z F)

theorem mapClass_def (x z : X _⦋0⦌) (F : X ⟶ Y) :
    mapClass x z F = SpacesΔ.homotopyClass (A := space x z)
      (B := space (F.app _ x) (F.app _ z)) (map x z F) := (rfl)

@[simp]
theorem mapClass_id (x z : X _⦋0⦌) : mapClass x z (𝟙 X) = 𝟙 _ := by
  rw [mapClass, map_id]
  exact SpacesΔ.homotopyClass_id _

@[simp]
theorem mapClass_comp {Z : SSet.{u}} [Z.Quasicategory] (x z : X _⦋0⦌) (F : X ⟶ Y)
    (G : Y ⟶ Z) :
    mapClass x z (F ≫ G) = mapClass x z F ≫ mapClass (F.app _ x) (F.app _ z) G := by
  rw [mapClass, map_comp]
  exact SpacesΔ.homotopyClass_comp (A := space x z) (B := space (F.app _ x) (F.app _ z))
    (C := space _ _) _ _

/-- The map on mapping spaces commutes with precomposition. -/
theorem mapClass_precompClass (z : X _⦋0⦌) (F : X ⟶ Y) (f : mk x ⟶ mk y) :
    mapClass y z F ≫ precompClass (F.app _ z) ((mapHomotopyCategory F).map f) =
      precompClass z f ≫ mapClass x z F := by
  obtain ⟨e, rfl⟩ := homMk_surjective f
  obtain ⟨H⟩ := homotopy_precomp_fiberMap (sliceModelMap z F) F
    (sliceModelMap_sliceModelπ _ _) e
  rw [fiberMap_sliceModelMap, fiberMap_sliceModelMap] at H
  erw [mapHomotopyCategory_map_homMk, precompClass_homMk, precompClass_homMk,
    mapClass, mapClass, ← SpacesΔ.homotopyClass_comp, ← SpacesΔ.homotopyClass_comp]
  exact SpacesΔ.homotopyClass_eq_iff.2 ⟨H⟩

end SSet.rightMappingSpace
