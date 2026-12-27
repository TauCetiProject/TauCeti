/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.DegreeThree
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer

/-!
# The third cohomology of the units of a finite Galois extension

If the units formation of a field `K` is a class formation, then the third cohomology of every
layer vanishes (`ClassFormation.subsingleton_H3`). This file transports this vanishing to the
ordinary group cohomology `H³(Gal(L/K), Lˣ)` of a finite Galois extension `L/K`.

## Main results

* `TauCeti.ClassFieldTheory.ClassFormation.subsingleton_groupCohomology_three_ofAlgebraAutOnUnits`:
  if the units formation of `K` is a class formation, `H³(Gal(L/K), Lˣ)` vanishes.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
-/

public section

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- If the units formation of `K` is a class formation, then for a finite Galois extension `L/K`
the third cohomology `H³(Gal(L/K), Lˣ)` vanishes. -/
theorem ClassFormation.subsingleton_groupCohomology_three_ofAlgebraAutOnUnits
    (cf : ClassFormation (unitsFormation K)) :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits K L) 3) := by
  have := cf.subsingleton_H3 (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))
  exact (layerCohomologyEquiv (IsSepClosed.lift : L →ₐ[K] SeparableClosure K) 3).symm.subsingleton

end TauCeti.ClassFieldTheory
