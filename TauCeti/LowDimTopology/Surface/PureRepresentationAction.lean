/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.RepresentationAction
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.LowDimTopology.Surface.PuncturePermutation

/-!
# Finite orbits under the pure orientation-preserving mapping classes

For a punctured surface `S`, the pure orientation-preserving mapping classes
(`TauCeti.PuncturedSurface.pureOrientationPreservingMappingClasses`) are the kernel of the
permutation of the finitely many punctures, so they have finite index in the orientation-preserving
mapping classes of the punctured carrier. Consequently a conjugacy class of representations of the
fundamental group of the carrier has finite orbit under the pure classes exactly when it has finite
orbit under all orientation-preserving classes.

## Main results

* `TauCeti.PuncturedSurface.finite_orbit_pureOrientationPreservingMappingClasses_iff`: a
  representation class has finite orbit under the pure classes if and only if it has finite
  orbit under the orientation-preserving classes.
-/

public section

open FundamentalGroup MonoidHom

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- **Finite orbits under pure classes.** A conjugacy class of representations of the
fundamental group of the punctured carrier has finite orbit under the pure orientation-preserving
mapping classes if and only if it has finite orbit under all orientation-preserving mapping
classes. -/
theorem finite_orbit_pureOrientationPreservingMappingClasses_iff [PathConnectedSpace S.carrier]
    {x : S.carrier} {K : Type*} [Group K] (c : ConjugacyClass (FundamentalGroup S.carrier x) K) :
    (MulAction.orbit S.pureOrientationPreservingMappingClasses c).Finite ↔
      (MulAction.orbit S.orientationPreservingCarrierMappingClasses c).Finite :=
  MulAction.finite_orbit_subgroup_iff_of_finiteIndex _ c

end TauCeti.PuncturedSurface
