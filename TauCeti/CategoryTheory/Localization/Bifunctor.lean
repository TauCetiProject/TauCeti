/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# Components of lifts of bifunctors to localizations

Let `F' : D₁ ⥤ D₂ ⥤ E` lift a bifunctor `F : C₁ ⥤ C₂ ⥤ E` along `L₁ : C₁ ⥤ D₁` and `L₂ : C₂ ⥤ D₂`,
in the sense of Mathlib's `CategoryTheory.Localization.Lifting₂`. Then `F'.obj (L₁.obj X₁)` lifts
`F.obj X₁`, and `F'.flip` lifts `F.flip`. This file states that the isomorphisms that exhibit these
lifts have the same components as the one for `F'`.
-/

public section

namespace CategoryTheory.Localization.Lifting₂

variable {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* E] (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁)
  (W₂ : MorphismProperty C₂) (F : C₁ ⥤ C₂ ⥤ E) (F' : D₁ ⥤ D₂ ⥤ E) [Lifting₂ L₁ L₂ W₁ W₂ F F']

/-- The lift of `F.obj X₁` given by a lift of the bifunctor `F` has the same components. -/
@[simp]
lemma fst_iso_hom_app (X₁ : C₁) (X₂ : C₂) :
    letI := Lifting₂.fst L₁ L₂ W₁ W₂ F F' X₁
    (Lifting.iso L₂ W₂ (F.obj X₁) (F'.obj (L₁.obj X₁))).hom.app X₂ =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ F F').hom.app X₁).app X₂ := (rfl)

@[simp]
lemma fst_iso_inv_app (X₁ : C₁) (X₂ : C₂) :
    letI := Lifting₂.fst L₁ L₂ W₁ W₂ F F' X₁
    (Lifting.iso L₂ W₂ (F.obj X₁) (F'.obj (L₁.obj X₁))).inv.app X₂ =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ F F').inv.app X₁).app X₂ := (rfl)

/-- The lift of `F.flip` given by a lift of the bifunctor `F` has the same components. -/
@[simp]
lemma flip_iso_hom_app_app (X₁ : C₁) (X₂ : C₂) :
    ((Lifting₂.iso L₂ L₁ W₂ W₁ F.flip F'.flip).hom.app X₂).app X₁ =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ F F').hom.app X₁).app X₂ := (rfl)

@[simp]
lemma flip_iso_inv_app_app (X₁ : C₁) (X₂ : C₂) :
    ((Lifting₂.iso L₂ L₁ W₂ W₁ F.flip F'.flip).inv.app X₂).app X₁ =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ F F').inv.app X₁).app X₂ := (rfl)

end CategoryTheory.Localization.Lifting₂
