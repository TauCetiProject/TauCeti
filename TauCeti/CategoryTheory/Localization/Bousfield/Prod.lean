/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.Bousfield
public import TauCeti.CategoryTheory.Products.Basic

/-!
# Bousfield localization onto a product factor

Replacing the second coordinate by a terminal object gives a reflection. When the terminal
object is zero, local pairs have zero second coordinate and pairs in the kernel have
zero first coordinate.
-/

public section

namespace CategoryTheory.Prod

open Limits

variable (C : Type*) [Category* C] {D : Type*} [Category* D] {Z : D}

/-- The unit of projection followed by insertion of a terminal object. -/
@[expose, simps! app_fst app_snd]
noncomputable def fstSectLUnit (hZ : IsTerminal Z) :
    𝟭 (C × D) ⟶ fst C D ⋙ sectL C Z :=
  NatTrans.prod (𝟙 (𝟭 C)) ((Functor.isTerminalConst D hZ).from (𝟭 D))

/-- Projection followed by insertion of a terminal object is a Bousfield localization. -/
theorem isBousfieldLocalization_fst_comp_sectL (hZ : IsTerminal Z) :
    (fst C D ⋙ sectL C Z).IsBousfieldLocalization (fstSectLUnit C hZ) where
  map_app _ := hom_ext rfl (hZ.hom_ext _ _)
  isIso_map_app X := by
    rw [Functor.comp_map, fst_map, fstSectLUnit_app_fst, (sectL C Z).map_id X.1]
    exact IsIso.id ((sectL C Z).obj X.1)

end CategoryTheory.Prod

namespace CategoryTheory.Limits.IsZero

open CategoryTheory.Prod

variable {C D : Type*} [Category* C] [Category* D] {Z : D}

/-- A pair is local precisely when its second coordinate is zero. -/
@[simp] theorem essImage_fst_comp_sectL_iff (hZ : IsZero Z) (X : C × D) :
    (fst C D ⋙ sectL C Z).essImage X ↔ IsZero X.2 := by
  rw [(isBousfieldLocalization_fst_comp_sectL C hZ.isTerminal).essImage_iff_isIso_app]
  rw [isIso_prod_iff, fstSectLUnit_app_fst, fstSectLUnit_app_snd]
  exact ⟨fun h ↦ hZ.of_iso (@asIso _ _ _ _ (hZ.isTerminal.from X.2) h.2),
    fun h ↦ ⟨inferInstance, h.isIso hZ _⟩⟩

/-- Projection followed by insertion of zero kills exactly the pairs with zero first entry. -/
theorem kernel_fst_comp_sectL_iff (hZ : IsZero Z) (X : C × D) :
    (fst C D ⋙ sectL C Z).kernel X ↔ IsZero X.1 := by
  simp [hZ]

end CategoryTheory.Limits.IsZero
