/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Descent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Descent of a property holding over a locus

Let `P` be a property of morphisms. A morphism `f : X ⟶ Y` has `P` *over* a morphism
`u : U ⟶ Y`, for instance over an open subscheme `U` of a scheme `Y`, when the base change
`X ×_Y U ⟶ U` has `P`. Mathlib's `CategoryTheory.MorphismProperty.DescendsAlong` says when `P`
itself can be checked after a base change. This file shows that the same holds for `P` over a
locus: if `P` is stable under base change and descends along a property `Q` stable under base
change, and `h : Y' ⟶ Y` has `Q`, then `f` has `P` over `u` exactly when the base change of `f`
along `h` has `P` over the base change of `u`
(`CategoryTheory.MorphismProperty.pullback_snd_iff_of_isPullback`). Similarly, for a morphism `f`
over `S` and `q : T' ⟶ T` with `Q`, the base change of `f` along `q ≫ g` has `P` exactly when the
base change along `g : T ⟶ S` does
(`CategoryTheory.MorphismProperty.overPullbackMap_comp_iff_of_descendsAlong`).

For schemes this applies to a finite morphism which is étale over the complement of its branch
locus, and to the base change of such a morphism along a field extension.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type*} [Category* C] {P Q : MorphismProperty C}

/-- **A property over a locus descends.** Let `f' : X' ⟶ Y'` and `u' : U' ⟶ Y'` be base changes of
`f : X ⟶ Y` and `u : U ⟶ Y` along `h : Y' ⟶ Y`. Suppose that `P` is stable under base change and
descends along a property `Q` stable under base change, and that `h` has `Q`. Then
`X' ×_{Y'} U' ⟶ U'` has `P` if and only if `X ×_Y U ⟶ U` has `P`: `f'` has `P` over `U'` exactly
when `f` has `P` over `U`. -/
theorem pullback_snd_iff_of_isPullback [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange]
    [P.DescendsAlong Q] {X Y X' Y' U U' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X' ⟶ X}
    {h : Y' ⟶ Y} {u : U ⟶ Y} {u' : U' ⟶ Y'} {b : U' ⟶ U} [HasPullback f u] [HasPullback f' u']
    (hf : IsPullback a f' f h) (hu : IsPullback b u' u h) (hh : Q h) :
    P (pullback.snd f' u') ↔ P (pullback.snd f u) :=
  -- `X' ×_{Y'} U' ⟶ U'` is the base change of `X ×_Y U ⟶ U` along `U' ⟶ U`, which has `Q`.
  iff_of_isPullback (IsPullback.pullback_map_snd hf.flip hu.w.symm).flip
    (Q.of_isPullback hu.flip hh)

/-- **A property of a base change descends.** Suppose that `P` is stable under base change and
descends along a property `Q` stable under base change, and that `q : T' ⟶ T` has `Q`. Then `P`
holds for the base change of `f` along `g : T ⟶ S` exactly when it holds for the base change along
`q ≫ g`. -/
theorem overPullbackMap_comp_iff_of_descendsAlong [P.IsStableUnderBaseChange]
    [Q.IsStableUnderBaseChange] [P.DescendsAlong Q] {S T T' : C} {X Y : Over S} (f : X ⟶ Y)
    {q : T' ⟶ T} (hq : Q q) (g : T ⟶ S) [HasPullbacksAlong q] [HasPullbacksAlong g] :
    P ((Over.pullback (q ≫ g)).map f).left ↔ P ((Over.pullback g).map f).left := by
  have : P.RespectsIso := IsStableUnderBaseChange.respectsIso
  rw [← P.overPullbackMap_comp_iff]
  exact iff_of_isPullback (Over.isPullback_pullback_map_left _ _) (Q.pullback_fst _ _ hq)

end CategoryTheory.MorphismProperty
