/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit

/-!
# Finite conjugacy orbits under finite-index subgroups

The automorphism group of a group acts on conjugacy classes of homomorphisms by pullback.
`TauCeti.HasFiniteConjugacyOrbitUnder H ρ` says that the orbit of `ρ.conjugacyClass` under
`H ≤ MulAut G` is finite. Main's `FiniteConjugacyOrbit.lean` proves that passing to a smaller
subgroup preserves finiteness (`mono`) and that finiteness for a subgroup of finite relative index
implies finiteness for the larger group (`of_finiteRelIndex`). This file packages these two
directions as an equivalence: for `L ≤ H` with finite relative index, the orbit is finite under
`H` exactly when it is finite under `L`. Consequently, a finite-index restriction of an
automorphism group has the same finite-orbit condition, the algebraic form of the finite-index
restriction step in `MappingClassGroupsAndCanonicalRepresentations` §6.3.

## Main results

* `TauCeti.hasFiniteConjugacyOrbitUnder_iff_of_finiteRelIndex`: finite relative index version.
* `TauCeti.hasFiniteConjugacyOrbitUnder_iff_of_finiteIndex`: finite-index subgroup version.
-/

public section

noncomputable section

namespace TauCeti

open MonoidHom _root_.MulAction

variable {G K : Type*} [Group G] [Group K]

/-- **Finite conjugacy orbits are invariant under finite-relative-index subgroups.** If
`L ≤ H ≤ MulAut G` and `L` has finite relative index in `H`, then for every `ρ : G →* K` the orbit
of `ρ.conjugacyClass` under `H` is finite if and only if its orbit under `L` is finite. -/
theorem hasFiniteConjugacyOrbitUnder_iff_of_finiteRelIndex {H L : Subgroup (MulAut G)}
    {ρ : G →* K} (hLH : L ≤ H) (hfin : L.IsFiniteRelIndex H) :
    HasFiniteConjugacyOrbitUnder H ρ ↔ HasFiniteConjugacyOrbitUnder L ρ :=
  ⟨fun h => h.mono hLH, fun h => h.of_finiteRelIndex hfin⟩

/-- **Finite conjugacy orbits are invariant under finite-index subgroups.** If `L ≤ H ≤ MulAut G`
and `L` has finite index in `MulAut G`, then for every `ρ : G →* K` the orbit of
`ρ.conjugacyClass` under `H` is finite if and only if its orbit under `L` is finite. -/
theorem hasFiniteConjugacyOrbitUnder_iff_of_finiteIndex {H L : Subgroup (MulAut G)}
    {ρ : G →* K} (hLH : L ≤ H) [L.FiniteIndex] :
    HasFiniteConjugacyOrbitUnder H ρ ↔ HasFiniteConjugacyOrbitUnder L ρ :=
  hasFiniteConjugacyOrbitUnder_iff_of_finiteRelIndex hLH
    (Subgroup.isFiniteRelIndex_of_finiteIndex (H := L) (K := H))

end TauCeti
