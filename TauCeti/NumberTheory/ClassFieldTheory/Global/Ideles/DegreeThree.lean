/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.Semilocal.DegreeThree

/-!
# The third cohomology of the ideles

For a finite Galois extension `K/F` of number fields with group `G`, a class of `H³(G, I_K)` is
zero when all its semi-local components are zero
(`eq_zero_of_forall_groupCohomology_map_semilocal_eq_zero`). The semi-local `H³` vanish at every
place, so `H³(G, I_K)` vanishes.

## Main results

* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_idelesRep`: `H³(G, I_K)` vanishes.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- For a finite Galois extension `K/F` of number fields with group `G`, the third cohomology
`H³(G, I_K)` of the ideles vanishes. -/
theorem subsingleton_groupCohomology_three_idelesRep :
    Subsingleton (groupCohomology (idelesRep F K) 3) :=
  subsingleton_of_forall_eq 0 fun _ ↦ eq_zero_of_forall_groupCohomology_map_semilocal_eq_zero K 3
    (fun v ↦ (HeightOneSpectrum.subsingleton_groupCohomology_three_semilocalUnitsRep v).elim _ _)
    (fun w ↦ (InfinitePlace.subsingleton_groupCohomology_three_infiniteSemilocalUnitsRep w
      ).elim _ _)

end TauCeti.ClassFieldTheory
