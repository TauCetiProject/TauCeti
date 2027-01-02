/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalEquivalence
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Accessible reflective localizations

A fully faithful right adjoint has pointwise invertible counit. Consequently colimits
in the reflective subcategory exist whenever the images of the diagrams admit colimits.
At a common accessibility cardinal for the source and the right adjoint, the target
inherits accessibility and hence, if the source is cocomplete, presentability.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace CategoryTheory.Bicategory.Adjunction

section

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  [SSet.IsFullyFaithful G.hom]

include adj

/-- The counit of a reflection admits a pointwise invertible representative. -/
theorem exists_homotopy_counit_of_isFullyFaithful :
    ∃ H : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj), ∀ y, (H.component y).IsEquivalence := by
  obtain ⟨H, hH⟩ := adj.exists_homotopy_counit
  refine ⟨H, fun y ↦ ?_⟩
  obtain ⟨e, he, h⟩ := hH y
  refine (Edge.isEquivalence_iff_of_edge_eq ((H.component_edge y).trans he.symm)).2 ?_
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← h]
  have := CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful adj.mapHomotopyCategory
  exact NatIso.isIso_app_of_isIso adj.mapHomotopyCategory.counit (HomotopyCategory.mk y)

/-- A reflection is essentially surjective on homotopy categories. -/
theorem essSurj_of_isFullyFaithful_right : (SSet.mapHomotopyCategory F.hom).EssSurj := by
  obtain ⟨H, h⟩ := adj.exists_homotopy_counit_of_isFullyFaithful
  exact (essSurj_mapHomotopyCategory_iff _).2 fun y ↦ ⟨G.hom.app _ y, H.component y, h y⟩

/-- A diagram in a reflective subcategory has a colimit if its image has one. -/
theorem exists_isColimit_of_isFullyFaithful_right {K : SSet.{u}} (p : K ⟶ D.obj)
    (h : ∃ c, coslice.IsColimit (p ≫ G.hom) c) : ∃ d, coslice.IsColimit p d := by
  obtain ⟨H, hH⟩ := adj.exists_homotopy_counit_of_isFullyFaithful
  have h' := coslice.exists_isColimit_iff_of_pointwiseEquivalence (H.precomp p)
    (fun k ↦ by rw [Homotopy.component_precomp]; exact hH _)
  rw [Category.comp_id, ← Category.assoc] at h'
  obtain ⟨c, hc⟩ := h
  exact h'.1 ⟨_, adj.leftAdjoint_isColimit_map hc⟩

/-- A reflection inherits the indicated filtered colimits. -/
theorem hasCardinalFilteredColimits_of_isFullyFaithful_right (κ : Cardinal.{w})
    [SSet.HasCardinalFilteredColimits C.obj κ] :
    SSet.HasCardinalFilteredColimits D.obj κ where
  exists_isColimit _ _ _ p := adj.exists_isColimit_of_isFullyFaithful_right p
    (SSet.HasCardinalFilteredColimits.exists_isColimit κ _)

/-- Accessibility descends to a reflective subcategory when the inclusion
preserves filtered colimits at the given accessibility cardinal. -/
theorem isCardinalAccessible_of_isFullyFaithful_right (κ : Cardinal.{w})
    [SSet.IsCardinalAccessible C.obj κ] [SSet.PreservesCardinalFilteredColimits G.hom κ] :
    SSet.IsCardinalAccessible D.obj κ := by
  have := adj.essSurj_of_isFullyFaithful_right
  have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := adj.hasCardinalFilteredColimits_of_isFullyFaithful_right κ
  exact adj.isCardinalAccessible_of_essSurj κ

end

/-- Small colimits descend along reflections. -/
theorem hasColimitsOfSize_of_isFullyFaithful_right
    {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    [SSet.IsFullyFaithful G.hom] [SSet.HasColimitsOfSize.{w, u} C.obj] :
    SSet.HasColimitsOfSize.{w, u} D.obj where
  exists_isColimit _ p := adj.exists_isColimit_of_isFullyFaithful_right p
    (SSet.HasColimitsOfSize.exists_isColimit _)

/-- A reflection of a cocomplete accessible quasicategory is presentable if the
inclusion preserves filtered colimits at the given accessibility cardinal. -/
theorem isPresentable_of_isFullyFaithful_right
    {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    [SSet.IsFullyFaithful G.hom] [SSet.HasColimitsOfSize.{w, u} C.obj]
    (κ : Cardinal.{w}) [SSet.IsCardinalAccessible C.obj κ]
    [SSet.PreservesCardinalFilteredColimits G.hom κ] : SSet.IsPresentable.{w, u} D.obj where
  exists_cardinal := ⟨κ, adj.isCardinalAccessible_of_isFullyFaithful_right κ⟩
  toHasColimitsOfSize := adj.hasColimitsOfSize_of_isFullyFaithful_right

end CategoryTheory.Bicategory.Adjunction
