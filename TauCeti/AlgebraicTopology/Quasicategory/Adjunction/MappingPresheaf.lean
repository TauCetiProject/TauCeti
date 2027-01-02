/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Bifunctor

/-!
# Naturality of adjunction on mapping spaces in the source

For each target object, adjunction induces an isomorphism of presheaves on the
homotopy category, valued in the homotopy category of spaces. In particular
mapping into any value of the right adjoint inverts every edge inverted by the
left adjoint.
-/

public section

open CategoryTheory SSet Simplicial TauCeti Opposite

universe u

namespace CategoryTheory.Bicategory.Adjunction

open SSet.HomotopyCategory SSet.rightMappingSpace TauCeti.SimplicialHomotopyCategory

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

/-- The mapping-space adjunction on homotopy classes of maps of spaces. -/
noncomputable def mappingClass (x : C.obj _⦋0⦌) (d : D.obj _⦋0⦌) :
    of (space (F.hom.app _ x) d) ⟶ of (space x (G.hom.app _ d)) :=
  mapClass (F.hom.app _ x) d G.hom ≫
    precompClass (G.hom.app _ d) (adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x))

instance isIso_mappingClass (x : C.obj _⦋0⦌) (d : D.obj _⦋0⦌) :
    IsIso (adj.mappingClass x d) := by
  obtain ⟨_, h⟩ := adj.exists_homotopy_unit
  obtain ⟨η, -, hη⟩ := h x
  rw [mappingClass, mapClass_def, hη, precompClass_homMk, ← SpacesΔ.homotopyClass_comp,
    SpacesΔ.isIso_homotopyClass_iff]
  exact adj.isWeakHomotopyEquivalence_map_comp_precomp x d η hη

/-- Mapping-space adjunction is contravariantly natural in the source. -/
theorem mappingClass_naturality {x y : C.obj _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) (d : D.obj _⦋0⦌) :
    precompClass d ((SSet.mapHomotopyCategory F.hom).map f) ≫ adj.mappingClass x d =
      adj.mappingClass y d ≫ precompClass (G.hom.app _ d) f := by
  let p : HomotopyCategory.mk (F.hom.app _ x) ⟶ HomotopyCategory.mk (F.hom.app _ y) :=
    (SSet.mapHomotopyCategory F.hom).map f
  let q : HomotopyCategory.mk (G.hom.app _ (F.hom.app _ x)) ⟶
      HomotopyCategory.mk (G.hom.app _ (F.hom.app _ y)) :=
    (SSet.mapHomotopyCategory G.hom).map p
  let η (a : C.obj _⦋0⦌) : HomotopyCategory.mk a ⟶
      HomotopyCategory.mk (G.hom.app _ (F.hom.app _ a)) :=
    adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk a)
  have ht : f ≫ η y = η x ≫ q := adj.mapHomotopyCategory.unit.naturality f
  have hn : mapClass (F.hom.app _ y) d G.hom ≫ precompClass (G.hom.app _ d) q =
      precompClass d p ≫ mapClass (F.hom.app _ x) d G.hom := mapClass_precompClass d G.hom p
  change precompClass d p ≫ mapClass (F.hom.app _ x) d G.hom ≫
      precompClass (G.hom.app _ d) (η x) =
    (mapClass (F.hom.app _ y) d G.hom ≫ precompClass (G.hom.app _ d) (η y)) ≫
      precompClass (G.hom.app _ d) f
  rw [Category.assoc, ← precompClass_comp, ht, precompClass_comp, ← Category.assoc,
    ← hn, Category.assoc]

/-- Adjunction as an isomorphism of presheaves valued in the homotopy
category of spaces, for a fixed target. -/
@[expose]
noncomputable def mappingPresheafIso (d : D.obj _⦋0⦌) :
    (SSet.mapHomotopyCategory F.hom).op ⋙ (bifunctor D.obj).flip.obj (HomotopyCategory.mk d) ≅
      (bifunctor C.obj).flip.obj (HomotopyCategory.mk (G.hom.app _ d)) :=
  NatIso.ofComponents (fun a : C.obj.HomotopyCategoryᵒᵖ ↦
    @asIso _ _ _ _ _ (adj.isIso_mappingClass (objEquiv a.unop) d))
    (fun {a b} f ↦ adj.mappingClass_naturality (x := objEquiv b.unop)
      (y := objEquiv a.unop) (Quiver.Hom.unop f) d)

include adj

/-- Testing an edge by mapping into the image of the right adjoint is
equivalent to testing its left adjoint image. -/
theorem isWeakHomotopyEquivalence_precomp_iff {x y : C.obj _⦋0⦌} (e : Edge x y)
    (d : D.obj _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.precomp (G.hom.app _ d) e) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.precomp d (e.map F.hom)) := by
  have h := adj.mappingClass_naturality (homMk e) d
  rw [mapHomotopyCategory_map_homMk] at h
  rw [← isIso_precompClass_iff, ← isIso_precompClass_iff,
    ← isIso_comp_left_iff (adj.mappingClass y d), ← h]
  exact @isIso_comp_right_iff _ _ _ _ _ _ _ (adj.isIso_mappingClass x d)

/-- The edges inverted by a left adjoint are detected by the mapping spaces
into values of the right adjoint. -/
theorem isEquivalence_map_iff_forall_precomp {x y : C.obj _⦋0⦌} (e : Edge x y) :
    (e.map F.hom).IsEquivalence ↔ ∀ d : D.obj _⦋0⦌,
      IsWeakHomotopyEquivalence (rightMappingSpace.precomp (G.hom.app _ d) e) := by
  simp_rw [adj.isWeakHomotopyEquivalence_precomp_iff e]
  refine ⟨fun h d ↦ ?_, fun h ↦ (e.map F.hom).isEquivalence_of_precomp (h _) (h _)⟩
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at h
  rw [← isIso_precompClass_iff]
  infer_instance

end CategoryTheory.Bicategory.Adjunction
