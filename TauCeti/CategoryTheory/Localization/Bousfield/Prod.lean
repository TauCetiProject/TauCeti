/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Products.Basic
public import TauCeti.CategoryTheory.Localization.Bousfield

/-!
# Bousfield localization onto a product factor

Replacing the second coordinate by a terminal object gives a reflection. When the terminal
object is zero, the local objects and the kernel are the two complementary factors.
-/

public section

namespace CategoryTheory.Prod

open Limits

variable (C : Type*) [Category* C] {D : Type*} [Category* D] {Z : D}

/-- The unit of projection followed by insertion of a terminal object. -/
noncomputable def fstSectLUnit (hZ : IsTerminal Z) :
    𝟭 (C × D) ⟶ fst C D ⋙ sectL C Z where
  app X := mkHom (𝟙 X.1) (hZ.from X.2)
  naturality _ _ f := hom_ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
    (hZ.hom_ext _ _)

/-- Projection followed by insertion of a terminal object is a Bousfield localization. -/
theorem isBousfieldLocalization_fst_comp_sectL (hZ : IsTerminal Z) :
    (fst C D ⋙ sectL C Z).IsBousfieldLocalization (fstSectLUnit C hZ) where
  map_app _ := hom_ext rfl (hZ.hom_ext _ _)
  isIso_map_app X := by
    change IsIso (𝟙 (X.1, Z))
    infer_instance

variable {C}

/-- A pair is local precisely when its second coordinate is zero. -/
theorem essImage_fst_comp_sectL_iff (hZ : IsZero Z) (X : C × D) :
    (fst C D ⋙ sectL C Z).essImage X ↔ IsZero X.2 := by
  rw [(isBousfieldLocalization_fst_comp_sectL C hZ.isTerminal).essImage_iff_isIso_app]
  change IsIso (mkHom (𝟙 X.1) (hZ.isTerminal.from X.2)) ↔ _
  rw [isIso_prod_iff]
  exact ⟨fun h ↦ hZ.of_iso (@asIso _ _ _ _ (hZ.isTerminal.from X.2) h.2),
    fun h ↦ ⟨inferInstanceAs (IsIso (𝟙 X.1)), h.isIso hZ _⟩⟩

/-- Projection followed by insertion of zero kills exactly the pairs with zero first entry. -/
theorem kernel_fst_comp_sectL_iff (hZ : IsZero Z) (X : C × D) :
    (fst C D ⋙ sectL C Z).kernel X ↔ IsZero X.1 := by
  change IsZero (X.1, Z) ↔ _
  constructor
  · intro h
    exact {
      unique_to Y := ⟨⟨⟨(h.to_ (Y, Z)).1⟩, fun f ↦ congrArg _root_.Prod.fst
        (h.eq_to (mkHom f (𝟙 Z)))⟩⟩
      unique_from Y := ⟨⟨⟨(h.from_ (Y, Z)).1⟩, fun f ↦ congrArg _root_.Prod.fst
        (h.eq_from (mkHom f (𝟙 Z)))⟩⟩ }
  · intro h
    exact {
      unique_to Y := ⟨⟨⟨mkHom (h.to_ Y.1) (hZ.to_ Y.2)⟩, fun f ↦
        hom_ext (h.eq_to f.1) (hZ.eq_to f.2)⟩⟩
      unique_from Y := ⟨⟨⟨mkHom (h.from_ Y.1) (hZ.from_ Y.2)⟩, fun f ↦
        hom_ext (h.eq_from f.1) (hZ.eq_from f.2)⟩⟩ }

end CategoryTheory.Prod
