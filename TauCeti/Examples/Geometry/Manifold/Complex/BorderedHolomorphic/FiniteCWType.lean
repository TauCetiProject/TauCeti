/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedAnnulus
import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc
import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.FiniteCWType

/-!
# Finite CW models of the closed disc and annulus

The native bordered atlases on the disc and annulus supply finite CW type through the Schottky
double and a regular sublevel. An arbitrary compact bordered atlas also supplies the typeclass
without a disconnectedness or nonemptiness hypothesis.
-/

public section

open Complex

namespace TauCeti.Examples.BorderedFiniteCWType

example : FiniteCWType UnitClosedDisc :=
  FiniteCWType.of_borderedRiemannSurface _

example (r₁ r₂ : ℝ) [Fact (0 < r₁)] [Fact (r₁ < r₂)] :
    FiniteCWType (closedAnnulus r₁ r₂) :=
  FiniteCWType.of_borderedRiemannSurface _

example (M : Type*) [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
    [HasGroupoid M borderedHolomorphicGroupoid] [T2Space M] [CompactSpace M] :
    FiniteCWType M :=
  inferInstance

end TauCeti.Examples.BorderedFiniteCWType
