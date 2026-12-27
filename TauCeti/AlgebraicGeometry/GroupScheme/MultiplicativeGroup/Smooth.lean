/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth

/-!
# The multiplicative group scheme is smooth and affine

For every scheme `S`, the multiplicative group scheme `𝔾_{m,S}` is smooth and affine over `S`. It is
the diagonalizable group scheme with character group `ℤ`, which is torsion-free, so this
follows from `TauCeti.GroupScheme.smooth_diagonalizable` and
`TauCeti.GroupScheme.isAffineHom_diagonalizable`.

## Main results

* `TauCeti.GroupScheme.Gm.smooth`: `𝔾_{m,S}` is smooth over `S`.
* `TauCeti.GroupScheme.Gm.isAffineHom`: `𝔾_{m,S}` is affine over `S`.
-/

public section

open AlgebraicGeometry

namespace TauCeti.GroupScheme.Gm

universe u

variable (S : Scheme.{u})

/-- The multiplicative group scheme over `S` is smooth over `S`. -/
instance smooth : Smooth (Gm S).X.hom :=
  have : IsAddTorsionFree (Additive (ULift.{u} (Multiplicative ℤ))) :=
    ⟨fun _ hn _ _ _ h ↦ congrArg ULift.up
      (nsmul_right_injective (M := ℤ) hn (congrArg ULift.down h))⟩
  -- `Gm S` is by definition the diagonalizable group scheme with this character group.
  inferInstanceAs (Smooth (diagonalizable S (Additive (ULift.{u} (Multiplicative ℤ)))).X.hom)

/-- The multiplicative group scheme over `S` is affine over `S`. -/
instance isAffineHom : IsAffineHom (Gm S).X.hom :=
  -- `Gm S` is by definition the diagonalizable group scheme with this character group.
  inferInstanceAs (IsAffineHom (diagonalizable S (Additive (ULift.{u} (Multiplicative ℤ)))).X.hom)

end TauCeti.GroupScheme.Gm
