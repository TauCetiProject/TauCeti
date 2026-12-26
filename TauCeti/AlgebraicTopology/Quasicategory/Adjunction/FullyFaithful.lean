/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.IsIso
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingPresheaf
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Full faithfulness of adjoints

A left adjoint is fully faithful exactly when its unit is invertible. Dually,
a right adjoint is fully faithful exactly when its counit is invertible.
For adjoints, full faithfulness is therefore detected on homotopy categories.
-/

public section

open CategoryTheory SSet Simplicial TauCeti

universe u

namespace SSet.rightMappingSpace

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]

theorem isIso_mapClass_iff (x y : X _⦋0⦌) (F : X ⟶ Y) :
    IsIso (mapClass x y F) ↔ IsWeakHomotopyEquivalence (map x y F) := by
  rw [mapClass_def, SpacesΔ.isIso_homotopyClass_iff]

/-- The condition on a map of mapping spaces is invariant under change of
source by an isomorphism in the homotopy category. -/
theorem isIso_mapClass_iff_of_iso {x x' : X _⦋0⦌} (y : X _⦋0⦌) (F : X ⟶ Y)
    (i : HomotopyCategory.mk x' ≅ HomotopyCategory.mk x) :
    IsIso (mapClass x y F) ↔ IsIso (mapClass x' y F) := by
  have h := mapClass_precompClass y F i.hom
  let p : HomotopyCategory.mk (F.app _ x') ≅ HomotopyCategory.mk (F.app _ x) :=
    (SSet.mapHomotopyCategory F).mapIso i
  have ht : mapClass x y F ≫ precompClass (F.app _ y) p.hom =
      precompClass y i.hom ≫ mapClass x' y F := h
  rw [← isIso_comp_right_iff _ (precompClass (F.app _ y) p.hom), ht, isIso_comp_left_iff]

end SSet.rightMappingSpace

namespace CategoryTheory.Bicategory.Adjunction

open SSet.rightMappingSpace SSet.modelCategoryQuillen

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

/-- At a source where the unit is invertible, the right adjoint induces an
equivalence of mapping spaces out of the image of the source. -/
theorem isIso_mapClass_right_of_isIso_unit_app (x : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (h : IsIso (adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x))) :
    IsIso (mapClass (F.hom.app _ x) d G.hom) := by
  obtain ⟨_, hη⟩ := adj.exists_homotopy_unit
  obtain ⟨η, -, he⟩ := hη x
  have hi : IsIso (HomotopyCategory.homMk η) := he ▸ h
  have ht := adj.isWeakHomotopyEquivalence_map_comp_precomp x d η he
  have hp := (isIso_precompClass_iff (G.hom.app _ d) η).1 inferInstance
  rw [isIso_mapClass_iff]
  exact IsWeakHomotopyEquivalence.of_postcomp _ (rightMappingSpace.precomp _ η)

/-- A left adjoint is fully faithful precisely when its unit is invertible. -/
theorem isFullyFaithful_left_iff_isIso_unit :
    SSet.IsFullyFaithful F.hom ↔ IsIso adj.unit := by
  refine ⟨fun _ ↦ adj.isIso_unit_of_isFullyFaithful, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  have hu := adj.isIso_unit_iff.1 h
  have hg := adj.isIso_mapClass_right_of_isIso_unit_app x (F.hom.app _ y)
    (NatIso.isIso_app_of_isIso adj.mapHomotopyCategory.unit (HomotopyCategory.mk x))
  obtain ⟨α, hα⟩ := QCat.exists_isEquivalence_of_iso (@asIso _ _ _ _ _ h)
  have he := isWeakHomotopyEquivalence_map_iff_of_isEquivalence hα x y
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  have hc : IsWeakHomotopyEquivalence (rightMappingSpace.map x y (F.hom ≫ G.hom)) :=
    he.1 (by change IsWeakHomotopyEquivalence (rightMappingSpace.map x y (𝟙 C.obj))
             rw [rightMappingSpace.map_id]; infer_instance)
  rw [rightMappingSpace.map_comp] at hc
  have := (isIso_mapClass_iff _ _ _).1 hg
  have := IsWeakHomotopyEquivalence.of_postcomp (rightMappingSpace.map x y F.hom)
    (rightMappingSpace.map _ _ G.hom)
  exact weakEquivalence_of_isWeakHomotopyEquivalence _

/-- A right adjoint is fully faithful precisely when its counit is invertible. -/
theorem isFullyFaithful_right_iff_isIso_counit :
    SSet.IsFullyFaithful G.hom ↔ IsIso adj.counit := by
  refine ⟨fun _ ↦ adj.isIso_counit_of_isFullyFaithful, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  have hc := adj.isIso_counit_iff.1 h
  let r := adj.mapHomotopyCategory.fullyFaithfulROfIsIsoCounit
  have := r.full
  have := r.faithful
  let i : HomotopyCategory.mk (F.hom.app _ (G.hom.app _ x)) ≅ HomotopyCategory.mk x :=
    (asIso adj.mapHomotopyCategory.counit).app (HomotopyCategory.mk x)
  have hi := adj.isIso_mapClass_right_of_isIso_unit_app (G.hom.app _ x) y
    (adj.mapHomotopyCategory.isIso_unit_app_of_iso (X := HomotopyCategory.mk x) (Iso.refl _))
  have := (isIso_mapClass_iff _ _ _).1 ((isIso_mapClass_iff_of_iso y G.hom i).2 hi)
  exact weakEquivalence_of_isWeakHomotopyEquivalence _


include adj

/-- Full faithfulness of a left adjoint is detected on homotopy categories. -/
theorem isFullyFaithful_left_of_mapHomotopyCategory
    [(SSet.mapHomotopyCategory F.hom).Full] [(SSet.mapHomotopyCategory F.hom).Faithful] :
    SSet.IsFullyFaithful F.hom :=
  adj.isFullyFaithful_left_iff_isIso_unit.2 (adj.isIso_unit_iff.2
    (CategoryTheory.Adjunction.unit_isIso_of_L_fully_faithful adj.mapHomotopyCategory))

/-- Full faithfulness of a right adjoint is detected on homotopy categories. -/
theorem isFullyFaithful_right_of_mapHomotopyCategory
    [(SSet.mapHomotopyCategory G.hom).Full] [(SSet.mapHomotopyCategory G.hom).Faithful] :
    SSet.IsFullyFaithful G.hom :=
  adj.isFullyFaithful_right_iff_isIso_counit.2 (adj.isIso_counit_iff.2
    (CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful adj.mapHomotopyCategory))

end CategoryTheory.Bicategory.Adjunction
