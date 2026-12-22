/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic

/-!
# The projective line is a prestable curve

Over every commutative ring `R`, the projective line `ℙ¹_R`
(`TauCeti.AlgebraicGeometry.projectiveLine`) is smooth of relative dimension one, proper and
geometrically integral over `R`, so it is a prestable family.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.prestableFamily`: `ℙ¹_R` is a prestable family over
  `R`.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

/-- The projective line over a commutative ring is a prestable family: it is smooth of relative
dimension one and proper, with geometrically connected fibres. -/
instance prestableFamily : PrestableFamily (projectiveLine R ↘ Spec (.of R)) :=
  .of_smooth _

end TauCeti.AlgebraicGeometry.projectiveLine
