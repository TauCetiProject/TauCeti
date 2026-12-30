/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Immersions into fibre products

A morphism `(f, g) : X ⟶ Y ×_S Z` into a fibre product of schemes is an immersion as soon as one of
its components is. Both statements are instances: the equation `f ≫ s = g ≫ t` is part of the term
`pullback.lift f g w`.

## Main results

* `AlgebraicGeometry.IsImmersion.pullbackLift_left` and
  `AlgebraicGeometry.IsImmersion.pullbackLift_right`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.IsImmersion

variable {X Y Z S : Scheme.{u}} {f : X ⟶ Y} {g : X ⟶ Z} {s : Y ⟶ S} {t : Z ⟶ S}

/-- A morphism into a fibre product is an immersion if its first component is. -/
instance pullbackLift_left [IsImmersion f] (w : f ≫ s = g ≫ t) :
    IsImmersion (pullback.lift f g w) := by
  have : IsImmersion (pullback.lift f g w ≫ pullback.fst s t) := by rwa [pullback.lift_fst]
  exact .of_comp _ (pullback.fst s t)

/-- A morphism into a fibre product is an immersion if its second component is. -/
instance pullbackLift_right [IsImmersion g] (w : f ≫ s = g ≫ t) :
    IsImmersion (pullback.lift f g w) := by
  have : IsImmersion (pullback.lift f g w ≫ pullback.snd s t) := by rwa [pullback.lift_snd]
  exact .of_comp _ (pullback.snd s t)

end AlgebraicGeometry.IsImmersion
