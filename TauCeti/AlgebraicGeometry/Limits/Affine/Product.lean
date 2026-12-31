/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Products of affine schemes

The product of two affine schemes in the category of schemes, that is, their fibre product over the
terminal scheme `Spec ℤ`, is affine (`AlgebraicGeometry.isAffine_prod`).
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The product of two affine schemes is affine. -/
instance isAffine_prod (X Y : Scheme.{u}) [IsAffine X] [IsAffine Y] : IsAffine (X ⨯ Y) :=
  .of_isPullback (.of_isLimit_binaryFan_of_isTerminal (prodIsProd X Y) terminalIsTerminal)

end AlgebraicGeometry
