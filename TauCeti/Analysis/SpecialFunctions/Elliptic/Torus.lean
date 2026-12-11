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
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Functions on a complex torus and their pullbacks to `ℂ`

Let `L` be a period pair and `X = ℂ / L` the complex torus, the orbit space
`AddAction.orbitRel.Quotient L.lattice ℂ` with its quotient complex structure. A function `h` on
`X` pulls back to a function `h ∘ mk` on `ℂ` with every vector of the lattice as a period
(`PeriodPair.periodic_comp_mk`). In the chart at the class of `z`, the function `h` reads as its
pullback near a representative of the class, which differs from `z` by a period of the pullback.
So `h` is meromorphic at the class of `z` exactly when its pullback is meromorphic at `z`
(`PeriodPair.meromorphicAt_mk_iff`), and its order there is the order of the pullback at `z`
(`PeriodPair.meromorphicOrderAt_mk`). An elliptic function for `L` is invariant under the lattice,
so it descends to `X` (`TauCeti.AddAction.orbitRelQuotientLift`), where it is meromorphic
(`PeriodPair.IsEllipticFunction.meromorphicAt_orbitRelQuotientLift`).

## Main declarations

* `PeriodPair.periodic_comp_mk`: the pullback of a function on the torus `ℂ / L` has every vector
  of the lattice as a period.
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

/-- The pullback of a function on the torus does not change under translation by the period from
`z` to the coordinate of the class of `z` in its chart. -/
private theorem comp_mk_comp_add_chartAt_sub (h : AddAction.orbitRel.Quotient L.lattice ℂ → ℂ)
    (z : ℂ) : (h ∘ mk) ∘ (· + (chartAt ℂ (mk z) (mk z) - z)) = h ∘ mk :=
  (periodic_comp_mk h <|
    L.lattice.orbitRelQuotient_mk_eq_mk_iff.1 (TauCeti.addQuotientMk_chartAt_self (mk z))).funext

/-- **Meromorphy on the torus is meromorphy of the pullback**: a function on the torus `ℂ / L` is
meromorphic at the class of `z` exactly when its pullback to `ℂ` is meromorphic at `z`. -/
theorem meromorphicAt_mk_iff {h : AddAction.orbitRel.Quotient L.lattice ℂ → ℂ} {z : ℂ} :
    MeromorphicAt h (mk z) ↔ _root_.MeromorphicAt (h ∘ mk) z := by
  -- in the chart at the class of `z`, `h` reads as its pullback near the coordinate of the class,
  -- which differs from `z` by a period of the pullback
  rw [meromorphicAt_def, MeromorphicAt.meromorphicAt_congr
      ((TauCeti.comp_chartAt_addQuotient_symm_eventuallyEq h (mk z)).filter_mono
        nhdsWithin_le_nhds),
    ← add_sub_cancel z (chartAt ℂ (mk z) (mk z)), ← meromorphicAt_comp_add_const_iff_meromorphicAt,
    comp_mk_comp_add_chartAt_sub]

/-- **Orders on the torus are orders of the pullback**: the order at the class of `z` of a function
on the torus `ℂ / L` is the order at `z` of its pullback to `ℂ`. -/
theorem meromorphicOrderAt_mk (h : AddAction.orbitRel.Quotient L.lattice ℂ → ℂ) (z : ℂ) :
    meromorphicOrderAt h (mk z) = _root_.meromorphicOrderAt (h ∘ mk) z := by
  -- in the chart at the class of `z`, `h` reads as its pullback near the coordinate of the class,
  -- which differs from `z` by a period of the pullback
  rw [meromorphicOrderAt_def, _root_.meromorphicOrderAt_congr
      ((TauCeti.comp_chartAt_addQuotient_symm_eventuallyEq h (mk z)).filter_mono
        nhdsWithin_le_nhds),
    ← add_sub_cancel z (chartAt ℂ (mk z) (mk z)),
    ← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, comp_mk_comp_add_chartAt_sub]

/-- The projection `ℂ → ℂ / L` maps punctured neighbourhoods of `z` into punctured neighbourhoods
of the class of `z`: near `z`, no other point differs from `z` by a period. -/
theorem tendsto_mk_nhdsNE (z : ℂ) : Tendsto mk (𝓝[≠] z) (𝓝[≠] (mk z)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((AddAction.isOpenQuotientMap_quotientMk.continuous.tendsto z).mono_left
      nhdsWithin_le_nhds) ?_
  have ht : Tendsto (· - z) (𝓝[≠] z) (𝓝[≠] (z - z)) :=
    ((Homeomorph.subRight z).map_punctured_nhds_eq z).le
  rw [sub_self] at ht
  filter_upwards [ht.eventually (L.eventually_notMem_lattice 0)] with u hu
  exact mt L.lattice.orbitRelQuotient_mk_eq_mk_iff.1 hu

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
