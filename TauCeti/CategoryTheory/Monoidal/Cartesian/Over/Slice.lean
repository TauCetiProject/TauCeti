/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-!
# Slices of a product over a base

Let `X` and `Y` be objects over `S`, in a category with pullbacks, and let `a` be a section of `X`,
that is, a morphism `𝟙_ (Over S) ⟶ X`. The slice `{a} × Y ⟶ X × Y`, `y ↦ (a, y)`, is the base change
of the projection `X × Y ⟶ X` along `a`
(`CategoryTheory.Over.isPullback_lift_toUnit_comp_id`), and similarly for the slice `X × {b}` of a
section `b` of `Y` (`CategoryTheory.Over.isPullback_lift_id_toUnit_comp`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C} {X Y : Over S}

/-- The slice `{a} × Y` is the base change of the projection `X × Y ⟶ X` along the point `a`. -/
theorem isPullback_lift_toUnit_comp_id (a : 𝟙_ (Over S) ⟶ X) :
    IsPullback (lift (toUnit Y ≫ a) (𝟙 Y)).left Y.hom (fst X Y).left a.left :=
  have H : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom := .of_hasPullback _ _
  H.of_sections (Over.w a)
    (by rw [← Over.comp_left, lift_snd, Over.id_left])
    (by rw [← Over.comp_left, lift_fst, Over.comp_left, Over.toUnit_left])

/-- The slice `X × {b}` is the base change of the projection `X × Y ⟶ Y` along the point `b`. -/
theorem isPullback_lift_id_toUnit_comp (b : 𝟙_ (Over S) ⟶ Y) :
    IsPullback (lift (𝟙 X) (toUnit X ≫ b)).left X.hom (snd X Y).left b.left :=
  have H : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom := .of_hasPullback _ _
  H.flip.of_sections (Over.w b)
    (by rw [← Over.comp_left, lift_fst, Over.id_left])
    (by rw [← Over.comp_left, lift_snd, Over.comp_left, Over.toUnit_left])

end CategoryTheory.Over
