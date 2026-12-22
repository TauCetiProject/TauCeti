/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.Log.FiniteIndex
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The units of a number field at a level of the finite ideles

Let `K` be a number field with ring of integers `𝓞 K`, and let `U` be an open subgroup of the
finite ideles `𝔸_{K,f}ˣ`. This file shows that the weighted logarithms of the units at level `U`
form a full lattice of rank `r₁ + r₂ − 1` in the hyperplane of vectors on the infinite places
with coordinate sum zero.

`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup` defines `Subgroup.levelUnits`,
the units of `𝓞 K` whose principal finite ideles lie in `U`. It identifies these units with
`Kˣ ∩ U` when `U` is contained in the everywhere-integral ideles
(`Subgroup.map_levelUnits_eq_comap_unitEmbedding`). The finite-index theorem
`Subgroup.finiteIndex_levelUnits` is in
`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology`.

## Main results

* `TauCeti.isZLattice_unitLogLattice_levelUnits` and `TauCeti.finrank_unitLogLattice_levelUnits`:
  for open `U`, their logarithms form a full lattice of rank `r₁ + r₂ − 1`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), §8.2.
-/

public noncomputable section

open IsDedekindDomain Module NumberField
open scoped NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **Units at an open level form a full logarithmic lattice.** If `U` is an open subgroup of the
finite ideles, then the weighted logarithms of the units at level `U` form a full lattice in the
hyperplane of vectors on the infinite places with coordinate sum zero. -/
theorem isZLattice_unitLogLattice_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    IsZLattice ℝ U.levelUnits.unitLogLattice :=
  have := U.finiteIndex_levelUnits hU
  inferInstance

/-- **Units at an open level form a lattice of rank `r₁ + r₂ − 1`.** If `U` is an open subgroup of
the finite ideles, then the logarithmic lattice of the units at level `U` has rank
`NumberField.Units.rank K = r₁ + r₂ − 1`. -/
theorem finrank_unitLogLattice_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    finrank ℤ U.levelUnits.unitLogLattice = Units.rank K :=
  have := U.finiteIndex_levelUnits hU
  U.levelUnits.finrank_unitLogLattice

end TauCeti
