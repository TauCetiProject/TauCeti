/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.EffectiveEpi.Comp

/-!
# Effective epimorphisms and pullback squares

Descent along `q : Y ⟶ Z` often needs every base change of `q` to be an effective epimorphism. This
is stated for the chosen pullbacks, as `[∀ {W} (f : W ⟶ Z), EffectiveEpi (pullback.fst f q)]`, so
that instance search finds it. This file transports the condition to arbitrary pullback squares, and
to the base changes of a base change of `q`.

## Main results

* `CategoryTheory.IsPullback.effectiveEpi_fst`: a side of a pullback square is an effective
  epimorphism if the corresponding projection of the chosen pullback is one.
* `CategoryTheory.IsPullback.effectiveEpi_pullback_fst`: if every base change of `q` is an effective
  epimorphism, then so is every base change of a base change of `q`.
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.IsPullback

variable {C : Type u} [Category.{v} C] {P X Y Z : C} {a : P ⟶ X} {c : P ⟶ Y} {f : X ⟶ Z} {q : Y ⟶ Z}

/-- The first projection of a pullback square is an effective epimorphism if that of the chosen
pullback is. -/
theorem effectiveEpi_fst [HasPullback f q] [EffectiveEpi (pullback.fst f q)]
    (h : IsPullback a c f q) : EffectiveEpi a := by
  rw [← h.isoPullback_hom_fst]
  infer_instance

/-- If every base change of `q` is an effective epimorphism, then so is every base change of a base
change `a` of `q`. -/
theorem effectiveEpi_pullback_fst [HasPullbacksAlong q]
    [∀ {W : C} (g : W ⟶ Z), EffectiveEpi (pullback.fst g q)] (h : IsPullback a c f q) {W : C}
    (g : W ⟶ X) [HasPullback g a] : EffectiveEpi (pullback.fst g a) :=
  ((IsPullback.of_hasPullback g a).paste_vert h).effectiveEpi_fst

end CategoryTheory.IsPullback
