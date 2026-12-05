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

Let `K` be a number field with ring of integers `𝓞 K`, and let `U` be a subgroup of the finite
ideles `𝔸_{K,f}ˣ`, a *level* when it is compact and open. The **units at level `U`** are the units
of `𝓞 K` whose principal finite idele lies in `U`, `Γ_U = 𝓞_Kˣ ∩ U`
(`U.levelUnits`). They are the arithmetic subgroup of `GL₁` cut out by `U`, the
congruence units when `U` is a principal congruence level.

When `U` is contained in the everywhere-integral units `Ôˣ`, as every compact subgroup is
(`TauCeti.le_integralUnits_of_isCompact`), an element of `Kˣ` whose principal finite idele lies
in `U` is a unit at every finite place, hence a unit of `𝓞 K`; so `Γ_U` is all of `Kˣ ∩ U`
(`TauCeti.map_levelUnits_eq_comap_unitEmbedding`). When `U` is open, `Γ_U` has finite index in
`𝓞_Kˣ`: the units of `𝓞 K` land in the compact group `Ôˣ`, in which `U ∩ Ôˣ` is open and hence of
finite index (`TauCeti.finiteIndex_levelUnits`).

Consequently, by Dirichlet's unit theorem, the weighted logarithms of the units at an open level
form a full lattice of rank `r₁ + r₂ − 1` in the hyperplane of vectors on the infinite places with
coordinate sum zero (`TauCeti.isZLattice_unitLogLattice_levelUnits`,
`TauCeti.finrank_unitLogLattice_levelUnits`). The connected archimedean quotient for `GL₁` divides
the logarithmic space by the lattice of logarithms of the totally positive units at the level.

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
  have := finiteIndex_levelUnits hU
  inferInstance

/-- **Units at an open level form a lattice of rank `r₁ + r₂ − 1`.** If `U` is an open subgroup of
the finite ideles, then the logarithmic lattice of the units at level `U` has rank
`NumberField.Units.rank K = r₁ + r₂ − 1`. -/
theorem finrank_unitLogLattice_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    finrank ℤ U.levelUnits.unitLogLattice = Units.rank K :=
  have := finiteIndex_levelUnits hU
  U.levelUnits.finrank_unitLogLattice

end TauCeti
