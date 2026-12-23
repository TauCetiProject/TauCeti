/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Regularity and dimension of the projective line

The projective line `ℙ¹_R` over a regular ring `R` is a regular scheme
(`TauCeti.AlgebraicGeometry.projectiveLine.isRegular`), since its local rings are regular
(`TauCeti.AlgebraicGeometry.projectiveLine.isRegularLocalRing_stalk`) and it is Noetherian. Being
smooth of relative dimension one, over a Noetherian ring of dimension at most one all its points
have codimension at most two (`TauCeti.AlgebraicGeometry.projectiveLine.coheight_le_two`). Over a
discrete valuation ring this makes `ℙ¹_R` a regular arithmetic surface.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Section 9.3,
  for `ℙ¹` over a discrete valuation ring as a regular model.
-/

public section

open Order

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R]

/-- **The projective line over a regular ring is a regular scheme.** Its local rings are regular
(`TauCeti.AlgebraicGeometry.projectiveLine.isRegularLocalRing_stalk`) and it is Noetherian. -/
instance isRegular [IsRegularRing R] : IsRegular (projectiveLine R) where
  isRegularLocalRing_stalk _ := inferInstance

/-- Over a Noetherian ring of dimension at most one, every point of the projective line has
codimension at most two. -/
theorem coheight_le_two [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (x : projectiveLine R) :
    coheight x ≤ 2 :=
  (projectiveLine R ↘ Spec (.of R)).coheight_le_add_one_of_krullDimLE x

end TauCeti.AlgebraicGeometry.projectiveLine
