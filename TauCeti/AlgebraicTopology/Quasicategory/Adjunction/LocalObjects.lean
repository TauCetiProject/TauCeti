/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingPresheaf
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.LocalObject
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Mapping-space characterization of reflective subcategories

The essential image of a fully faithful right adjoint consists precisely of the
objects local for the edges inverted by its left adjoint. Testing locality on
the unit components alone suffices.
-/

public section

open CategoryTheory SSet Simplicial

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- Edges sent by a map of simplicial sets to equivalences. -/
def invertedEdges (F : X ⟶ Y) : Set (X _⦋1⦌) :=
  {w | ((Edge.mk' w).map F).IsEquivalence}

@[simp]
theorem Edge.mem_invertedEdges_iff {x y : X _⦋0⦌} (e : Edge x y) (F : X ⟶ Y) :
    e.edge ∈ invertedEdges F ↔ (e.map F).IsEquivalence :=
  Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' e.edge).map F) (e' := e.map F) rfl

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj

/-- The image of any right adjoint is local for the edges inverted by the left adjoint. -/
theorem isLocalObject_right (d : D.obj _⦋0⦌) :
    IsLocalObject (invertedEdges F.hom) (G.hom.app _ d) :=
  fun _ _ e he ↦ (adj.isEquivalence_map_iff_forall_precomp e).1
    ((e.mem_invertedEdges_iff F.hom).1 he) d

/-- The class of edges inverted by the left adjoint is determined by its local objects. -/
theorem mem_invertedEdges_iff_forall_isLocalObject {x y : C.obj _⦋0⦌} (e : Edge x y) :
    e.edge ∈ invertedEdges F.hom ↔ ∀ z : C.obj _⦋0⦌, IsLocalObject (invertedEdges F.hom) z →
      IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e) :=
  ⟨fun he _ hz ↦ hz e he, fun h ↦ (e.mem_invertedEdges_iff F.hom).2
    ((adj.isEquivalence_map_iff_forall_precomp e).2 fun d ↦ h _ (adj.isLocalObject_right d))⟩

variable [SSet.IsFullyFaithful G.hom]

/-- Every representative of a unit component of a reflection is inverted. -/
theorem unit_mem_invertedEdges (x : C.obj _⦋0⦌)
    (η : Edge x (G.hom.app _ (F.hom.app _ x)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x) = HomotopyCategory.homMk η) :
    η.edge ∈ invertedEdges F.hom := by
  rw [η.mem_invertedEdges_iff, Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    ← mapHomotopyCategory_map_homMk, ← hη]
  have := CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful adj.mapHomotopyCategory
  have := NatIso.isIso_app_of_isIso adj.mapHomotopyCategory.counit
    ((SSet.mapHomotopyCategory F.hom).obj (HomotopyCategory.mk x))
  exact @isIso_of_comp_hom_eq_id _ _ _ _ _ this _ (adj.mapHomotopyCategory.left_triangle_components
    (HomotopyCategory.mk x))

/-- A section on homotopy classes of the unit test already gives locality on
all mapping spaces. -/
theorem isLocalObject_iff_unit_splits (x : C.obj _⦋0⦌) :
    IsLocalObject (invertedEdges F.hom) x ↔
      ∃ r, adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x) ≫ r = 𝟙 _ := by
  obtain ⟨_, h⟩ := adj.exists_homotopy_unit
  obtain ⟨η, -, hη⟩ := h x
  rw [hη]
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · exact (rightMappingSpace.bijective_comp_of_precomp x η
      (hx η (adj.unit_mem_invertedEdges x η hη))).2 (𝟙 _)
  · exact (adj.isLocalObject_right (F.hom.app _ x)).of_retract
      ⟨HomotopyCategory.homMk η, r, hr⟩

/-- It suffices to test a vertex against its own unit component. -/
theorem isLocalObject_iff_precomp_unit (x : C.obj _⦋0⦌)
    (η : Edge x (G.hom.app _ (F.hom.app _ x)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x) = HomotopyCategory.homMk η) :
    IsLocalObject (invertedEdges F.hom) x ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.precomp x η) := by
  refine ⟨fun hx ↦ hx η (adj.unit_mem_invertedEdges x η hη), fun h ↦ ?_⟩
  rw [adj.isLocalObject_iff_unit_splits x, hη]
  exact (rightMappingSpace.bijective_comp_of_precomp x η h).2 (𝟙 _)

/-- Local objects are exactly the vertices fixed by the reflection. -/
theorem isLocalObject_iff_isIso_unit (x : C.obj _⦋0⦌) :
    IsLocalObject (invertedEdges F.hom) x ↔
      IsIso (adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x)) := by
  obtain ⟨_, h⟩ := adj.exists_homotopy_unit
  obtain ⟨η, -, hη⟩ := h x
  have he := adj.unit_mem_invertedEdges x η hη
  have hl := adj.isLocalObject_right (F.hom.app _ x)
  rw [hη]
  refine ⟨fun hx ↦ ?_, fun hi ↦ ?_⟩
  · exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk η).1 (hx.isEquivalence hl η he)
  · exact (IsLocalObject.iff_of_iso (@asIso _ _ _ _ _ hi)).2 hl

/-- The essential image of a fully faithful right adjoint is exactly the
mapping-space orthogonal of the class inverted by the left adjoint. -/
theorem isLocalObject_iff_mem_essImage (x : C.obj _⦋0⦌) :
    IsLocalObject (invertedEdges F.hom) x ↔
      (SSet.mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk x) :=
  (adj.isLocalObject_iff_isIso_unit x).trans
    (CategoryTheory.Adjunction.isIso_unit_app_iff_mem_essImage adj.mapHomotopyCategory)

end CategoryTheory.Bicategory.Adjunction
