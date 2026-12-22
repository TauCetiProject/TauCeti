/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.RepresentationAction
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.Topology.Homotopy.Isotopy.FinitePunctures

/-!
# Finite orbits of representation classes under pure mapping classes

Let `X` be a compact Hausdorff space and `P ⊆ X` a finite set of punctures with a connected
puncture basis. The ambient mapping classes of the punctured complement `Pᶜ` permute the
punctures (`TauCeti.punctureMappingClassPerm`); the kernel of this permutation homomorphism is
the group of pure mapping classes, those with a representative fixing every puncture
(`TauCeti.mem_punctureMappingClassPerm_ker_iff_exists`). Since the punctures form a finite set,
the pure mapping classes have finite index (`TauCeti.finiteIndex_punctureMappingClassPerm_ker`).

Consequently a conjugacy class of representations of `π₁(Pᶜ, x)` has finite orbit under the pure
mapping classes exactly when it has finite orbit under all ambient mapping classes of `Pᶜ`. This is
the finite-index comparison between the pure and full mapping class groups used to state
finiteness of the mapping class orbit of a representation.

## Main results

* `TauCeti.finite_orbit_punctureMappingClassPerm_ker_iff`: a representation class has finite
  orbit under the pure mapping classes if and only if it has finite orbit under all ambient
  mapping classes.
-/

public section

open FundamentalGroup MonoidHom

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {P : Set X}

/-- **Finite orbits under pure mapping classes.** A conjugacy class of representations of the
fundamental group of the punctured complement has finite orbit under the pure mapping classes if
and only if it has finite orbit under all ambient mapping classes. -/
theorem finite_orbit_punctureMappingClassPerm_ker_iff [PathConnectedSpace (Pᶜ : Set X)]
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P) {x : (Pᶜ : Set X)} {K : Type*} [Group K]
    (c : ConjugacyClass (FundamentalGroup (Pᶜ : Set X) x) K) :
    (MulAction.orbit (punctureMappingClassPerm hP hloc).ker c).Finite ↔
      (MulAction.orbit (AmbientMappingClassGroup (Pᶜ : Set X)) c).Finite :=
  have := finiteIndex_punctureMappingClassPerm_ker hP hloc
  MulAction.finite_orbit_subgroup_iff_of_finiteIndex _ c

end TauCeti
