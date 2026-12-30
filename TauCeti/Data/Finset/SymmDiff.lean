/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SymmDiff

/-!
# Symmetric differences of finsets and images

## Main results

* `Finset.card_image_map_symmDiff`: an injection intertwining two maps preserves the number of
  points in which a finite set differs from its image.
-/

public section

open scoped symmDiff

namespace Finset

/-- An injection `e` carrying a map `f` to a map `g` preserves the number of points in which a
finite set differs from its image: `|g(e(F)) △ e(F)| = |f(F) △ F|`. For a translation `f` this
compares translation boundaries, for instance those in an additive type and in its multiplicative
form. -/
theorem card_image_map_symmDiff {X Y : Type*} [DecidableEq X] [DecidableEq Y] {f : X → X}
    {g : Y → Y} (e : X ↪ Y) (h : ∀ x, g (e x) = e (f x)) (F : Finset X) :
    #(((F.map e).image g) ∆ F.map e) = #((F.image f) ∆ F) := by
  have hF : (F.map e).image g = (F.image f).image e := by
    ext y
    simp [h]
  rw [hF, map_eq_image, ← image_symmDiff _ _ e.injective, card_image_of_injective _ e.injective]

end Finset
