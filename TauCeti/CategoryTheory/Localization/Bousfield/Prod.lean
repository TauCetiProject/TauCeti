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
    -- Projection retains the identity component and insertion maps the other to the identity.
    change IsIso (𝟙 (X.1, Z))
    infer_instance

end CategoryTheory.Prod

namespace CategoryTheory.Limits.IsZero

open CategoryTheory.Prod

variable {C D : Type*} [Category* C] [Category* D] {Z : D}

/-- A pair is local precisely when its second coordinate is zero. -/
@[simp] theorem essImage_fst_comp_sectL_iff (hZ : IsZero Z) (X : C × D) :
    (fst C D ⋙ sectL C Z).essImage X ↔ IsZero X.2 := by
  rw [(isBousfieldLocalization_fst_comp_sectL C hZ.isTerminal).essImage_iff_isIso_app]
  -- The product transformation pairs the identity with the unique map to Z.
  change IsIso (mkHom (𝟙 X.1) (hZ.isTerminal.from X.2)) ↔ _
  rw [isIso_prod_iff]
  exact ⟨fun h ↦ hZ.of_iso (@asIso _ _ _ _ (hZ.isTerminal.from X.2) h.2),
    fun h ↦ ⟨inferInstanceAs (IsIso (𝟙 X.1)), h.isIso hZ _⟩⟩

/-- Projection followed by insertion of zero kills exactly the pairs with zero first entry. -/
@[simp high] theorem kernel_fst_comp_sectL_iff (hZ : IsZero Z) (X : C × D) :
    (fst C D ⋙ sectL C Z).kernel X ↔ IsZero X.1 := by
  -- The kernel tests whether the image of X, definitionally (X.1, Z), is zero.
  change IsZero (X.1, Z) ↔ _
  have cancel (A : Type _) (B : Type _) (hB : Nonempty (Unique B)) :
      Nonempty (Unique (A × B)) ↔ Nonempty (Unique A) := by
    obtain ⟨u⟩ := hB
    exact (Equiv.prodUnique A B).uniqueCongr.nonempty_congr
  constructor
  · intro h
    exact {
      unique_to Y := (cancel _ _ (hZ.unique_to Z)).mp (h.unique_to (Y, Z))
      unique_from Y := (cancel _ _ (hZ.unique_from Z)).mp (h.unique_from (Y, Z)) }
  · intro h
    exact {
      unique_to Y := (cancel _ _ (hZ.unique_to Y.2)).mpr (h.unique_to Y.1)
      unique_from Y := (cancel _ _ (hZ.unique_from Y.2)).mpr (h.unique_from Y.1) }

end CategoryTheory.Limits.IsZero
