/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.Localization.HomEquiv

/-!
# Maps from colocal objects in a localization

If maps out of an object invert the morphisms being localized, maps from its image can be
computed in the original category.
-/

public section

namespace CategoryTheory.Functor

open Localization Opposite

variable {C D : Type*} [Category* C] [Category* D] {W : MorphismProperty C}

/-- Maps out of a colocal object can be computed before localization. -/
theorem map_bijective_of_isColocal (L : C ⥤ D) [L.IsLocalization W] {X Y : C}
    (hX : W.isColocal X) : Function.Bijective (L.map : (X ⟶ Y) → _) := by
  suffices h : Function.Bijective (W.Q.map : (X ⟶ Y) → _) by
    simpa only [Function.comp_def, homEquiv_map] using (homEquiv W W.Q L).bijective.comp h
  refine ⟨fun f g hfg ↦ ?_, fun φ ↦ ?_⟩
  · have hinv : W.IsInvertedBy (coyoneda.obj (op X)) := fun _ _ w hw ↦
      (isIso_iff_bijective _).2 (hX _ hw)
    have h := (AreEqualizedByLocalization.mk W f g W.Q hfg).map_eq_of_isInvertedBy _ hinv
    have he : 𝟙 X ≫ f = 𝟙 X ≫ g := types_congr_hom h (𝟙 X)
    simpa only [Category.id_comp] using he
  · -- Extend along a zigzag by lifting each inverse step using colocality.
    induction φ using Construction.hom_induction_fixed_source with
    | id => exact ⟨𝟙 X, W.Q.map_id X⟩
    | comp_map f _ h =>
        obtain ⟨g, rfl⟩ := h
        exact ⟨g ≫ f, W.Q.map_comp g f⟩
    | comp_wInv w hw _ h =>
        obtain ⟨g, rfl⟩ := h
        obtain ⟨k, rfl⟩ := (hX w hw).2 g
        refine ⟨k, ?_⟩
        rw [Functor.map_comp, Category.assoc, Construction.wInv_eq_isoOfHom_inv,
          isoOfHom_hom_inv_id, Category.comp_id]

end CategoryTheory.Functor
