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

Let `k` be a field whose units formation is a class formation, for example a local field. This file
proves `H³(Gal(E/k), Eˣ) = 0` for every finite Galois extension `E/k`. Here `Eˣ` is the concrete
Galois module `Rep.ofAlgebraAutOnUnits k E`, and not the level of an abstract layer.

## Main results

* `TauCeti.ClassFieldTheory.ClassFormation.subsingleton_groupCohomology_three_units`:
  `H³(Gal(E/k), Eˣ) = 0`.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §4.
* J.-P. Serre, *Local Fields*, Chapter XI, §3.
-/

public section

namespace TauCeti.ClassFieldTheory

/-- **`H³(Gal(E/k), Eˣ) = 0`** for a finite Galois extension `E/k` of a field `k` whose units
formation is a class formation. -/
theorem ClassFormation.subsingleton_groupCohomology_three_units
    {k : Type} [Field k] (cf : ClassFormation (unitsFormation k)) (E : Type) [Field E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E] :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits k E) 3) :=
  have := cf.subsingleton_H3 (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup k E))
  (layerCohomologyEquiv (IsSepClosed.lift : E →ₐ[k] SeparableClosure k)
    3).symm.injective.subsingleton

end TauCeti.ClassFieldTheory
