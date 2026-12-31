/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Descent

/-!
# Descent of diagonals of morphisms of schemes

If a property `P` of morphisms of schemes descends along `Q`, then so does its diagonal. This is
Mathlib's diagonal descent instance from `Mathlib.CategoryTheory.MorphismProperty.Descent`,
restated here for schemes with `P` and `Q` explicit, because instance search cannot apply that
instance to a concrete property of morphisms of schemes.

## Main results

* `AlgebraicGeometry.descendsAlong_diagonal`: Mathlib's descent of diagonals, stated for an
  explicit property of morphisms of schemes. It is used for descent of quasi-separatedness in
  `TauCeti.AlgebraicGeometry.Descent.QuasiCompact` and of separatedness in
  `TauCeti.AlgebraicGeometry.Descent.Proper`.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

universe u

/-- **Diagonals descend.** If `P` descends along `Q`, then so does its diagonal. This is Mathlib's
diagonal descent instance from `Mathlib.CategoryTheory.MorphismProperty.Descent`, stated for
schemes with `P` and `Q` explicit. Instance search cannot apply that instance to a concrete
property such as `@QuasiCompact` or `@IsClosedImmersion`: their type
`{X Y : Scheme} → (X ⟶ Y) → Prop` is `MorphismProperty Scheme` only after unfolding
`MorphismProperty`, which it does not do when assigning the instance's argument `P`. -/
theorem descendsAlong_diagonal (P Q : MorphismProperty Scheme.{u}) [DescendsAlong P Q]
    [P.RespectsIso] [Q.IsStableUnderBaseChange] : DescendsAlong (diagonal P) Q :=
  inferInstance

end AlgebraicGeometry
