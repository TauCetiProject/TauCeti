/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Kan extensions and epimorphisms

The functor of right Kan extension along `L : A ⥤ B` preserves epimorphisms if the limits over the
categories `StructuredArrow Y L`, which compute its values, preserve epimorphisms
(`CategoryTheory.Functor.preservesEpimorphisms_ran`). This holds in particular if these limits are
exact.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, Chapter X (Kan extensions).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]

/-- Right Kan extension along `L`, with values in a category with pushouts, preserves epimorphisms
if limits over each `StructuredArrow Y L` exist and preserve epimorphisms. -/
instance preservesEpimorphisms_ran [HasPushouts E] (L : A ⥤ B)
    [∀ Y, HasLimitsOfShape (StructuredArrow Y L) E]
    [∀ Y, (lim : (StructuredArrow Y L ⥤ E) ⥤ E).PreservesEpimorphisms] :
    (L.ran (H := E)).PreservesEpimorphisms where
  preserves {M N} f hf := by
    have (Y : B) : Epi ((L.ran.map f).app Y) := by
      let φ := whiskerLeft (StructuredArrow.proj Y L) f
      have h : (L.ran.map f).app Y =
          (L.ranObjObjIsoLimit M Y).hom ≫ lim.map φ ≫ (L.ranObjObjIsoLimit N Y).inv := by
        rw [← Category.assoc, Iso.eq_comp_inv]
        refine limit.hom_ext fun g ↦ ?_
        have := NatTrans.congr_app (L.ranCounit.naturality f) g.right
        simp only [comp_map, whiskeringLeft_obj_map, NatTrans.comp_app, whiskerLeft_app,
          id_map] at this
        simp only [Category.assoc, ranObjObjIsoLimit_hom_π, lim_map, limMap_π,
          ranObjObjIsoLimit_hom_π_assoc, φ, whiskerLeft_app]
        rw [← NatTrans.naturality_assoc]
        exact congrArg _ this
      have (k : StructuredArrow Y L) : Epi (φ.app k) := by
        rw [whiskerLeft_app]
        infer_instance
      have := NatTrans.epi_of_epi_app φ
      exact h ▸ inferInstance
    exact NatTrans.epi_of_epi_app _

end CategoryTheory.Functor
