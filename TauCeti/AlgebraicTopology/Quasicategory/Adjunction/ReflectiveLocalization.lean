/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Localization
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# A localization admitting a right adjoint is reflective

The universal property on homotopy categories suffices to force the counit
to be invertible. Consequently a left adjoint is a localization if and only
if its right adjoint is fully faithful.
-/

public section

open CategoryTheory SSet Simplicial

universe u

namespace CategoryTheory.Adjunction

open CategoryTheory.Functor

variable {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A}

/-- The counit is invertible if restriction along the left adjoint is fully
faithful on endofunctors of its target. -/
theorem isIso_counit_of_fullyFaithfulWhiskeringLeft (adj : L ⊣ R)
    (h : ((whiskeringLeft A B B).obj L).FullyFaithful) : IsIso adj.counit := by
  let t : L ⋙ 𝟭 B ⟶ L ⋙ R ⋙ L := whiskerRight adj.unit L
  let s : 𝟭 B ⟶ R ⋙ L := h.preimage t
  have hs (a : A) : s.app (L.obj a) = L.map (adj.unit.app a) :=
    NatTrans.congr_app (h.map_preimage t) a
  refine ⟨s, ?_, ?_⟩
  · ext b
    have he : adj.counit.app b ≫ s.app b =
        s.app (L.obj (R.obj b)) ≫ L.map (R.map (adj.counit.app b)) :=
      s.naturality (adj.counit.app b)
    erw [NatTrans.comp_app, he, hs, ← L.map_comp, adj.right_triangle_components, L.map_id,
      NatTrans.id_app]
    rfl
  · apply h.map_injective
    ext a
    change s.app (L.obj a) ≫ adj.counit.app (L.obj a) = 𝟙 _
    erw [hs, adj.left_triangle_components]
    rfl

end CategoryTheory.Adjunction

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj

/-- A localization with a right adjoint is reflective, even if the marking
is smaller than the whole class inverted by the localization. -/
theorem isFullyFaithful_right_of_isLocalization {W : Set (C.obj _⦋1⦌)}
    (h : IsLocalization F.hom W) : SSet.IsFullyFaithful G.hom := by
  have hl := h.isLocalization_mapHomotopyCategory
  rw [adj.isFullyFaithful_right_iff_isIso_counit, adj.isIso_counit_iff]
  exact adj.mapHomotopyCategory.isIso_counit_of_fullyFaithfulWhiskeringLeft
    (Localization.fullyFaithfulWhiskeringLeft (SSet.mapHomotopyCategory F.hom)
      (MorphismProperty.ofHoms fun w : W ↦ HomotopyCategory.homMk (Edge.mk' (w : C.obj _⦋1⦌)))
      D.obj.HomotopyCategory)

/-- An adjunction exhibits a reflective localization exactly when its right
adjoint is fully faithful. -/
theorem isLocalization_iff_isFullyFaithful_right :
    IsLocalization F.hom (invertedEdges F.hom) ↔ SSet.IsFullyFaithful G.hom :=
  ⟨fun h ↦ adj.isFullyFaithful_right_of_isLocalization h,
    fun _ ↦ adj.isLocalization_of_isFullyFaithful_right⟩

end CategoryTheory.Bicategory.Adjunction
