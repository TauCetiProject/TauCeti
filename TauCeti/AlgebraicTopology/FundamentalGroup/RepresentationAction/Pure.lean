/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.RepresentationAction
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.Topology.Homotopy.Isotopy.FinitePunctures
import Mathlib.Data.Finite.Perm

/-!
# Finite orbits of representation classes under pure mapping classes

Let `X` be a compact Hausdorff space and `P ⊆ X` a finite set of punctures with a connected
puncture basis. The ambient mapping classes of the punctured complement `Pᶜ` permute the
punctures (`TauCeti.punctureMappingClassPerm`); the kernel of this permutation homomorphism is
the group of pure mapping classes, those with a representative fixing every puncture
(`TauCeti.mem_punctureMappingClassPerm_ker_iff_exists`). Since the punctures form a finite set,
the pure mapping classes have finite index, dividing `(#P)!`.

Consequently a conjugacy class of representations of `π₁(Pᶜ, x)` has finite orbit under the pure
mapping classes exactly when it has finite orbit under all ambient mapping classes of `Pᶜ`. This is
the finite-index comparison between the pure and full mapping class groups used to state
finiteness of the mapping class orbit of a representation.

## Main results

* `TauCeti.index_punctureMappingClassPerm_ker_dvd`: the pure mapping classes have index dividing
  `(#P)!`.
* `TauCeti.finiteIndex_punctureMappingClassPerm_ker`: the pure mapping classes have finite index.
* `TauCeti.finite_orbit_punctureMappingClassPerm_ker_iff`: a representation class has finite
  orbit under the pure mapping classes if and only if it has finite orbit under all ambient
  mapping classes.
-/

public section

open FundamentalGroup MonoidHom

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {P : Set X}

/-- The pure mapping classes of a space with finitely many punctures have index dividing the
factorial of the number of punctures. -/
theorem index_punctureMappingClassPerm_ker_dvd (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    (punctureMappingClassPerm hP hloc).ker.index ∣ (Nat.card P).factorial := by
  have : Finite P := hP.to_subtype
  rw [Subgroup.index_ker, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

/-- The pure mapping classes of a space with finitely many punctures have finite index. -/
theorem finiteIndex_punctureMappingClassPerm_ker (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    (punctureMappingClassPerm hP hloc).ker.FiniteIndex :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos (index_punctureMappingClassPerm_ker_dvd hP hloc)
    (Nat.factorial_pos _))⟩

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
