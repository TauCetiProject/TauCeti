/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.LocalObjects
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Reflections are localizations

A map with a homotopy section and a unit homotopy whose components are marked
satisfies the localization universal property if it inverts the markings.
In particular a left adjoint with fully faithful right adjoint is the localization
at its inverted edges, or already at representatives of its unit components.
-/

public section

open CategoryTheory MonoidalClosed SSet Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {X Y E : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ X}

private lemma nonempty_iso_of_pointwise [E.Quasicategory] {f g : X ⟶ E}
    (H : Homotopy f g) (h : ∀ x, (H.component x).IsEquivalence) :
    Nonempty (mk ((ihomObj₀Equiv X E).symm f) ≅ mk ((ihomObj₀Equiv X E).symm g)) := by
  refine nonempty_iso_mk_iff.2 ⟨(ihomEdgeEquiv f g).symm H, ?_⟩
  apply (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2
  intro x
  simpa only [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] using h x

/-- A deformation onto a homotopy section induces a localization at any inverted
class containing the components of the deformation. -/
theorem isLocalization_of_homotopy_section [Y.Quasicategory] {W : Set (X _⦋1⦌)}
    (η : Homotopy (𝟙 X) (F ≫ G)) (ε : Homotopy (G ≫ F) (𝟙 Y))
    (hε : ∀ y, (ε.component y).IsEquivalence)
    (hW : W ⊆ invertedEdges F) (hη : ∀ x, (η.component x).edge ∈ W) :
    IsLocalization F W := by
  refine isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso.2
    ⟨fun w hw ↦ ?_, fun E _ ↦ ⟨fun g hg ↦ ?_, fun a b ⟨i⟩ ↦ ?_⟩⟩
  · exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
      ((Edge.mem_invertedEdges_iff (Edge.mk' w) F).1 (hW hw))
  · have h : ∀ x, ((η.postcomp g).component x).IsEquivalence := by
      intro x
      rw [Homotopy.component_postcomp]
      exact (Edge.isEquivalence_iff_of_edge_eq
        (e := (η.component x).map g) (e' := (Edge.mk' (η.component x).edge).map g) rfl).2
          (hg _ (hη x))
    obtain ⟨j⟩ := nonempty_iso_of_pointwise (η.postcomp g) h
    rw [Category.id_comp, Category.assoc] at j
    exact ⟨G ≫ g, ⟨j.symm⟩⟩
  · have h (a : Y ⟶ E) : Nonempty (mk ((ihomObj₀Equiv _ _).symm (G ≫ F ≫ a)) ≅
        mk ((ihomObj₀Equiv _ _).symm a)) := by
      have h' := nonempty_iso_of_pointwise (ε.postcomp a) (fun y ↦ by
        rw [Homotopy.component_postcomp]
        exact (hε y).map a)
      rwa [Category.assoc, Category.id_comp] at h'
    obtain ⟨j⟩ := h a
    obtain ⟨k⟩ := h b
    have l := (mapHomotopyCategory ((pre G).app E)).mapIso i
    simp only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm] at l
    exact ⟨j.symm ≪≫ l ≪≫ k⟩

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  [SSet.IsFullyFaithful G.hom]

include adj

/-- A reflection is a localization at the components of a representative
of the unit. The same representative works for every intermediate marking. -/
theorem exists_isLocalization_unit :
    ∃ η : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom),
      Set.range (fun x ↦ (η.component x).edge) ⊆ invertedEdges F.hom ∧
      ∀ W : Set (C.obj _⦋1⦌), Set.range (fun x ↦ (η.component x).edge) ⊆ W →
        W ⊆ invertedEdges F.hom → IsLocalization F.hom W := by
  obtain ⟨η, hη⟩ := adj.exists_homotopy_unit
  obtain ⟨ε, hε⟩ := adj.exists_homotopy_counit
  have he : ∀ y, (ε.component y).IsEquivalence := by
    intro y
    obtain ⟨e, he, h⟩ := hε y
    refine (Edge.isEquivalence_iff_of_edge_eq ((ε.component_edge y).trans he.symm)).2 ?_
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← h]
    have := CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful adj.mapHomotopyCategory
    exact NatIso.isIso_app_of_isIso adj.mapHomotopyCategory.counit (HomotopyCategory.mk y)
  refine ⟨η, ?_, fun _ hW h ↦ isLocalization_of_homotopy_section η ε he h
    (fun x ↦ hW ⟨x, rfl⟩)⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨e, h, hu⟩ := hη x
  change (η.component x).edge ∈ invertedEdges F.hom
  rw [η.component_edge, ← h]
  exact adj.unit_mem_invertedEdges x e hu

/-- A left adjoint with fully faithful right adjoint is the localization at
all edges it inverts. -/
theorem isLocalization_of_isFullyFaithful_right :
    IsLocalization F.hom (invertedEdges F.hom) := by
  obtain ⟨_, h, H⟩ := adj.exists_isLocalization_unit
  exact H _ h (Set.Subset.refl _)

end CategoryTheory.Bicategory.Adjunction
