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

More generally, let `a` be a point of `X` with values in an object `s : S' ⟶ S` over `S`. The slice
over `a` is then the base change of `Y` to `S'`, and it maps to `X × Y` by `y ↦ (a, y)`
(`CategoryTheory.Over.isPullback_lift_map_toUnit_comp_counit`). Similarly, the slice over a point
`b` of `Y` is the base change of `X`
(`CategoryTheory.Over.isPullback_lift_counit_map_toUnit_comp`).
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

/-- The slice of `X × Y` over a point `a` of `X` with values in `s : S' ⟶ S`: the base change of `Y`
along `s` is the base change of the projection `X × Y ⟶ X` along `a`. -/
theorem isPullback_lift_map_toUnit_comp_counit {S' : C} (s : S' ⟶ S)
    (a : (Over.map s).obj (𝟙_ (Over S')) ⟶ X) :
    IsPullback
      (lift ((Over.map s).map (toUnit _) ≫ a) ((Over.mapPullbackAdj s).counit.app Y) :
        (Over.map s).obj ((Over.pullback s).obj Y) ⟶ X ⊗ Y).left
      ((Over.pullback s).obj Y).hom (fst X Y).left a.left := by
  refine IsPullback.of_right ?_ (by rw [← Over.comp_left, lift_fst]; simp)
    (isPullback_snd_left_fst_left X Y)
  rw [← Over.comp_left, lift_snd, Over.mapPullbackAdj_counit_app]
  simpa using IsPullback.of_hasPullback Y.hom s

/-- The slice of `X × Y` over a point `b` of `Y` with values in `s : S' ⟶ S`: the base change of `X`
along `s` is the base change of the projection `X × Y ⟶ Y` along `b`. -/
theorem isPullback_lift_counit_map_toUnit_comp {S' : C} (s : S' ⟶ S)
    (b : (Over.map s).obj (𝟙_ (Over S')) ⟶ Y) :
    IsPullback
      (lift ((Over.mapPullbackAdj s).counit.app X) ((Over.map s).map (toUnit _) ≫ b) :
        (Over.map s).obj ((Over.pullback s).obj X) ⟶ X ⊗ Y).left
      ((Over.pullback s).obj X).hom (snd X Y).left b.left := by
  refine IsPullback.of_right ?_ (by rw [← Over.comp_left, lift_snd]; simp)
    (isPullback_snd_left_fst_left X Y).flip
  rw [← Over.comp_left, lift_fst, Over.mapPullbackAdj_counit_app]
  simpa using IsPullback.of_hasPullback X.hom s

end CategoryTheory.Over
