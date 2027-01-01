/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Pushforward along a continuous functor commutes with change of coefficients

Let `Φ : C ⥤ D` be a continuous functor from a site `(C, J)` to a site `(D, K)`, and let
`R : A ⥤ B` be a functor between coefficient categories which sends sheaves to sheaves on both
sites. The pushforward `Φ.sheafPushforwardContinuous` precomposes a sheaf with `Φ`, and
`sheafCompose` postcomposes it with `R`, so the two operations commute.

## Main declarations

* `CategoryTheory.Functor.sheafComposeCompSheafPushforwardContinuousIso`: the pushforward along `Φ`
  commutes with `R`. Both directions are the identity on each sheaf and on sections.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (Φ : C ⥤ D) {A B : Type*} [Category* A]
  [Category* B] (R : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [Φ.IsContinuous J K] [J.HasSheafCompose R] [K.HasSheafCompose R]

/-- The pushforward of sheaves along a continuous functor `Φ` commutes with the functor on sheaves
given by a functor `R` between the coefficient categories. -/
def sheafComposeCompSheafPushforwardContinuousIso :
    sheafCompose K R ⋙ Φ.sheafPushforwardContinuous B J K ≅
      Φ.sheafPushforwardContinuous A J K ⋙ sheafCompose J R :=
  -- Both composites send `F` to `U ↦ R (F (Φ U))` by definition.
  Iso.refl _

/-- The component of `sheafComposeCompSheafPushforwardContinuousIso` at a sheaf is the identity. Its
source and target agree by definition, but not syntactically. -/
lemma sheafComposeCompSheafPushforwardContinuousIso_hom_app (F : Sheaf K A) :
    (sheafComposeCompSheafPushforwardContinuousIso Φ R J K).hom.app F =
      𝟙 ((Φ.sheafPushforwardContinuous B J K).obj ((sheafCompose K R).obj F)) :=
  (rfl)

/-- The component of the inverse of `sheafComposeCompSheafPushforwardContinuousIso` at a sheaf is
the identity. Its source and target agree by definition, but not syntactically. -/
lemma sheafComposeCompSheafPushforwardContinuousIso_inv_app (F : Sheaf K A) :
    (sheafComposeCompSheafPushforwardContinuousIso Φ R J K).inv.app F =
      𝟙 ((Φ.sheafPushforwardContinuous B J K).obj ((sheafCompose K R).obj F)) :=
  (rfl)

/-- The comparison `sheafComposeCompSheafPushforwardContinuousIso` is the identity on sections. -/
@[simp]
lemma sheafComposeCompSheafPushforwardContinuousIso_hom_app_hom_app (F : Sheaf K A) (U : Cᵒᵖ) :
    ((sheafComposeCompSheafPushforwardContinuousIso Φ R J K).hom.app F).hom.app U =
      𝟙 (R.obj (F.obj.obj (Φ.op.obj U))) :=
  (rfl)

/-- The inverse of `sheafComposeCompSheafPushforwardContinuousIso` is the identity on sections. -/
@[simp]
lemma sheafComposeCompSheafPushforwardContinuousIso_inv_app_hom_app (F : Sheaf K A) (U : Cᵒᵖ) :
    ((sheafComposeCompSheafPushforwardContinuousIso Φ R J K).inv.app F).hom.app U =
      𝟙 (R.obj (F.obj.obj (Φ.op.obj U))) :=
  (rfl)

end CategoryTheory.Functor
