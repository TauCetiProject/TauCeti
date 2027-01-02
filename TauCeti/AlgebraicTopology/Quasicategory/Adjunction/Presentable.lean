/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable

/-!
# Compact generation along an essentially surjective left adjoint

The image of a family generating under filtered colimits generates the target, and it
consists of compact objects if the right adjoint preserves the same filtered colimits.
The target only needs these particular colimits for the accessibility result.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace SSet

variable {C D : SSet.{u}} [D.Quasicategory] {κ : Cardinal.{w}}

/-- Essentially surjective functors preserving filtered colimits carry generating
families to generating families. -/
theorem GeneratesUnderCardinalFilteredColimits.image {S : Set (C _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (f : C ⟶ D)
    [(mapHomotopyCategory f).EssSurj] [PreservesCardinalFilteredColimits f κ] :
    GeneratesUnderCardinalFilteredColimits ((fun x ↦ f.app _ x) '' S) κ := by
  rw [generatesUnderCardinalFilteredColimits_iff] at hS ⊢
  intro y
  obtain ⟨x, e, he⟩ := (essSurj_mapHomotopyCategory_iff f).1 inferInstance y
  obtain ⟨K, hK, hf, p, hp, c, hc, ⟨i⟩⟩ := hS x
  have := he.isIso_homotopyCategoryHomMk
  refine ⟨K, hK, hf, p ≫ f, fun k ↦ ⟨_, hp k, rfl⟩, _,
    PreservesCardinalFilteredColimits.isColimit_map (f := f) κ (Category.id_comp _) hc, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_π]
  exact ⟨(asIso (HomotopyCategory.homMk e)).symm ≪≫ (mapHomotopyCategory f).mapIso i⟩

/-- Accessibility descends when an essentially surjective functor preserves
filtered colimits and compact objects at the same cardinal. -/
theorem IsCardinalAccessible.of_essSurj [C.Quasicategory] (f : C ⟶ D)
    (κ : Cardinal.{w}) [IsCardinalAccessible C κ] [IsLocallySmall.{w} D]
    [HasCardinalFilteredColimits D κ] [(mapHomotopyCategory f).EssSurj]
    [PreservesCardinalFilteredColimits f κ]
    (hc : ∀ x : C _⦋0⦌, IsCardinalCompact x κ → IsCardinalCompact (f.app _ x) κ) :
    IsCardinalAccessible D κ where
  isRegular := IsCardinalAccessible.isRegular (C := C)
  isLocallySmall := inferInstance
  hasCardinalFilteredColimits := inferInstance
  exists_generators := by
    obtain ⟨S, hS, h, hg⟩ := exists_generators (C := C) (κ := κ)
    refine ⟨_, ?_, ?_, hg.image f⟩
    · infer_instance
    · rintro _ ⟨x, hx, rfl⟩
      exact hc x (h x hx)

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj in
/-- Left adjoints preserve filtered colimits in any indexing universe. -/
theorem leftAdjoint_preservesCardinalFilteredColimits (κ : Cardinal.{w}) :
    SSet.PreservesCardinalFilteredColimits F.hom κ where
  isColimit_map K _ _ p q h c hc := by
    rw [Category.id_comp] at h
    subst q
    exact adj.leftAdjoint_isColimit_map hc

include adj in
/-- An essentially surjective left adjoint transfers accessibility at the given
cardinal when its right adjoint preserves filtered colimits at that cardinal. -/
theorem isCardinalAccessible_of_essSurj (κ : Cardinal.{w}) [SSet.IsCardinalAccessible C.obj κ]
    [(SSet.mapHomotopyCategory F.hom).EssSurj] [SSet.HasCardinalFilteredColimits D.obj κ]
    [SSet.PreservesCardinalFilteredColimits G.hom κ] : SSet.IsCardinalAccessible D.obj κ := by
  have := SSet.IsCardinalAccessible.isLocallySmall (C := C.obj) (κ := κ)
  have := adj.isLocallySmall_of_essSurj.{w}
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  exact SSet.IsCardinalAccessible.of_essSurj F.hom κ fun x _ ↦ adj.isCardinalCompact_obj x κ

/-- An essentially surjective left adjoint as above has presentable target if the
target admits all small colimits. -/
theorem isPresentable_of_essSurj {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) (κ : Cardinal.{w}) [SSet.IsCardinalAccessible C.obj κ]
    [(SSet.mapHomotopyCategory F.hom).EssSurj] [SSet.HasColimitsOfSize.{w, u} D.obj]
    [SSet.PreservesCardinalFilteredColimits G.hom κ] : SSet.IsPresentable.{w, u} D.obj where
  exists_cardinal := by
    have := SSet.HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} D.obj κ
    exact ⟨κ, adj.isCardinalAccessible_of_essSurj κ⟩
  toHasColimitsOfSize := inferInstance

end CategoryTheory.Bicategory.Adjunction
