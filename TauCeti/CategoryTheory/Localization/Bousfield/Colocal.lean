/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.StructuredArrow
public import Mathlib.CategoryTheory.ObjectProperty.Local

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
  refine ⟨fun f g hfg ↦ ?_, fun φ ↦ ?_⟩
  · have hinv : W.IsInvertedBy (coyoneda.obj (op X)) := fun _ _ w hw ↦
      (isIso_iff_bijective _).2 (hX _ hw)
    have h := (AreEqualizedByLocalization.mk W f g L hfg).map_eq_of_isInvertedBy _ hinv
    have he : 𝟙 X ≫ f = 𝟙 X ≫ g := types_congr_hom h (𝟙 X)
    simpa only [Category.id_comp] using he
  · refine induction_structuredArrow L W
      (fun a ↦ ∃ g : X ⟶ a.right, L.map g = a.hom) ?_ ?_ ?_ (StructuredArrow.mk φ)
    · exact ⟨𝟙 X, L.map_id X⟩
    · intro _ _ f φ hφ
      simp only [StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self] at hφ
      obtain ⟨g, rfl⟩ := hφ
      exact ⟨g ≫ f, L.map_comp g f⟩
    · intro _ _ w hw φ hφ
      simp only [StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self] at hφ
      obtain ⟨g, rfl⟩ := hφ
      obtain ⟨k, rfl⟩ := (hX w hw).2 g
      exact ⟨k, by simp only [StructuredArrow.mk_hom_eq_self, Functor.map_comp,
        Category.assoc, isoOfHom_hom_inv_id, Category.comp_id]⟩

end CategoryTheory.Functor
