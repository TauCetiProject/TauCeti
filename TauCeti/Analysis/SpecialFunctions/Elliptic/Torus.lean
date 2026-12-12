/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Topology.IsLocalHomeomorph.PuncturedNhds

/-!
# Functions on a complex torus and their pullbacks to `ℂ`

Let `L` be a period pair and `X = ℂ / L` the complex torus, the orbit space
`AddAction.orbitRel.Quotient L.lattice ℂ` with its quotient complex structure. A function `h` on
`X` pulls back to a function `h ∘ mk` on `ℂ` with every vector of the lattice as a period
(`PeriodPair.periodic_comp_mk`). The projection `mk : ℂ → X` is a local biholomorphism
(`PeriodPair.isLocalDiffeomorph_mk`), so `h` is meromorphic at the class of `z` exactly when its
pullback is meromorphic at `z` (`PeriodPair.meromorphicAt_mk_iff`), with the same order there
(`PeriodPair.meromorphicOrderAt_mk`), and `mk` maps punctured neighbourhoods into punctured
neighbourhoods (`PeriodPair.tendsto_mk_nhdsNE`). These are the general rules for a local
biholomorphism (`TauCeti.RiemannSurface.meromorphicAt_comp_iff_of_isLocalDiffeomorphAt`,
`TauCeti.RiemannSurface.meromorphicOrderAt_comp_of_isLocalDiffeomorphAt`) and for a local
homeomorphism (`IsLocalHomeomorph.map_nhdsNE_eq`). An elliptic function for `L` is invariant
under the lattice, so it descends to `X` (`TauCeti.AddAction.orbitRelQuotientLift`), where it is
meromorphic (`PeriodPair.IsEllipticFunction.meromorphicAt_orbitRelQuotientLift`).

## Main declarations

* `PeriodPair.periodic_comp_mk`: the pullback of a function on the torus `ℂ / L` has every vector
  of the lattice as a period.
* `PeriodPair.isLocalDiffeomorph_mk`: the projection `ℂ → ℂ / L` is a local biholomorphism.
* `PeriodPair.meromorphicAt_mk_iff`, `PeriodPair.meromorphicOrderAt_mk`: a function on the torus
  is meromorphic at the class of `z` exactly when its pullback to `ℂ` is meromorphic at `z`, and
  it has the same order there.
* `PeriodPair.tendsto_mk_nhdsNE`: the projection `ℂ → ℂ / L` maps punctured neighbourhoods into
  punctured neighbourhoods.
* `PeriodPair.IsEllipticFunction.meromorphicAt_orbitRelQuotientLift`: an elliptic function
  descends to a meromorphic function on the torus.
-/

public section

open Filter Function Topology TauCeti.RiemannSurface

open scoped Manifold

namespace PeriodPair

variable {L : PeriodPair}

/-- The orbit projection `ℂ → ℂ / L`. -/
local notation "mk" => Quotient.mk (AddAction.orbitRel L.lattice ℂ)

/-! ### Functions on the torus and their pullbacks to `ℂ` -/

/-- **A function on the torus pulls back to a lattice-periodic function on `ℂ`**: every vector of
the lattice is a period of the pullback. -/
theorem periodic_comp_mk {α : Type*} (h : AddAction.orbitRel.Quotient L.lattice ℂ → α) {l : ℂ}
    (hl : l ∈ L.lattice) : Periodic (h ∘ mk) l := fun z ↦
  congrArg h (L.lattice.orbitRelQuotient_mk_eq_mk_iff.2 (by simpa using hl))

variable (L) in
/-- **The projection `ℂ → ℂ / L` is a local biholomorphism**, as the orbit projection of the free,
properly discontinuous action of the lattice by translations. -/
theorem isLocalDiffeomorph_mk : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 mk :=
  TauCeti.isLocalDiffeomorph_addQuotientMk

/-- **Meromorphy on the torus is meromorphy of the pullback**: a function on the torus `ℂ / L` is
meromorphic at the class of `z` exactly when its pullback to `ℂ` is meromorphic at `z`. -/
theorem meromorphicAt_mk_iff {h : AddAction.orbitRel.Quotient L.lattice ℂ → ℂ} {z : ℂ} :
    MeromorphicAt h (mk z) ↔ _root_.MeromorphicAt (h ∘ mk) z := by
  rw [← meromorphicAt_comp_iff_of_isLocalDiffeomorphAt (L.isLocalDiffeomorph_mk z),
    meromorphicAt_iff_meromorphicAt]

/-- **Orders on the torus are orders of the pullback**: the order at the class of `z` of a function
on the torus `ℂ / L` is the order at `z` of its pullback to `ℂ`. -/
theorem meromorphicOrderAt_mk (h : AddAction.orbitRel.Quotient L.lattice ℂ → ℂ) (z : ℂ) :
    meromorphicOrderAt h (mk z) = _root_.meromorphicOrderAt (h ∘ mk) z := by
  rw [← meromorphicOrderAt_comp_of_isLocalDiffeomorphAt (L.isLocalDiffeomorph_mk z),
    meromorphicOrderAt_eq_meromorphicOrderAt]

/-- The projection `ℂ → ℂ / L` maps punctured neighbourhoods of `z` into punctured neighbourhoods
of the class of `z`. -/
theorem tendsto_mk_nhdsNE (z : ℂ) : Tendsto mk (𝓝[≠] z) (𝓝[≠] (mk z)) :=
  (L.isLocalDiffeomorph_mk.isLocalHomeomorph.map_nhdsNE_eq z).le

/-! ### Elliptic functions on the torus -/

namespace IsEllipticFunction

variable {f : ℂ → ℂ}

/-- **An elliptic function descends to a meromorphic function on the torus** `ℂ / L`. -/
theorem meromorphicAt_orbitRelQuotientLift (hf : L.IsEllipticFunction f)
    (x : AddAction.orbitRel.Quotient L.lattice ℂ) :
    MeromorphicAt
      (TauCeti.AddAction.orbitRelQuotientLift f (map_vadd_of_periodic hf.periodic)) x := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rw [meromorphicAt_mk_iff, TauCeti.AddAction.orbitRelQuotientLift_comp_mk]
  exact hf.meromorphic z

end IsEllipticFunction

end PeriodPair
