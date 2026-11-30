/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.RepresentationAction
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.LowDimTopology.Surface.PuncturePermutation
import Mathlib.Data.Finite.Perm

/-!
# Finite orbits under the pure orientation-preserving mapping classes

For a punctured surface `S`, the pure orientation-preserving mapping classes
(`TauCeti.PuncturedSurface.pureOrientationPreservingMappingClasses`) are the kernel of the
permutation of the finitely many punctures, so they have finite index, dividing `n!` for `n`
punctures, in the orientation-preserving mapping classes of the punctured carrier. Consequently a
conjugacy class of representations of the fundamental group of the carrier has finite orbit
under the pure classes exactly when it has finite orbit under all orientation-preserving classes.

## Main results

* `TauCeti.PuncturedSurface.index_pureOrientationPreservingMappingClasses_dvd`: the pure classes
  have index dividing `n!`.
* `TauCeti.PuncturedSurface.finiteIndex_pureOrientationPreservingMappingClasses`: the pure classes
  have finite index.
* `TauCeti.PuncturedSurface.finite_orbit_pureOrientationPreservingMappingClasses_iff`: a
  representation class has finite orbit under the pure classes if and only if it has finite
  orbit under the orientation-preserving classes.
-/

public section

open FundamentalGroup MonoidHom

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- The pure orientation-preserving mapping classes have index dividing the factorial of the
number of punctures. -/
theorem index_pureOrientationPreservingMappingClasses_dvd :
    S.pureOrientationPreservingMappingClasses.index ∣ (Nat.card S.punctures).factorial := by
  have hker : S.pureOrientationPreservingMappingClasses = S.orientationPreservingPuncturePerm.ker :=
    Subgroup.ext fun g ↦ (S.mem_pureOrientationPreservingMappingClasses_iff g).trans
      MonoidHom.mem_ker.symm
  rw [hker, Subgroup.index_ker, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

/-- The pure orientation-preserving mapping classes have finite index. -/
theorem finiteIndex_pureOrientationPreservingMappingClasses :
    S.pureOrientationPreservingMappingClasses.FiniteIndex :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos
    S.index_pureOrientationPreservingMappingClasses_dvd (Nat.factorial_pos _))⟩

/-- **Finite orbits under pure classes.** A conjugacy class of representations of the
fundamental group of the punctured carrier has finite orbit under the pure orientation-preserving
mapping classes if and only if it has finite orbit under all orientation-preserving mapping
classes. -/
theorem finite_orbit_pureOrientationPreservingMappingClasses_iff [PathConnectedSpace S.carrier]
    {x : S.carrier} {K : Type*} [Group K] (c : ConjugacyClass (FundamentalGroup S.carrier x) K) :
    (MulAction.orbit S.pureOrientationPreservingMappingClasses c).Finite ↔
      (MulAction.orbit S.orientationPreservingCarrierMappingClasses c).Finite :=
  have := S.finiteIndex_pureOrientationPreservingMappingClasses
  MulAction.finite_orbit_subgroup_iff_of_finiteIndex _ c

end TauCeti.PuncturedSurface
