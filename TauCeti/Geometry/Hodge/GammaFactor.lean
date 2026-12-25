/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.ShiftedGamma
public import TauCeti.Geometry.Hodge.ArchimedeanRealization

/-!
# The archimedean Gamma factor of a Hodge structure

A pure Hodge structure with a real Betti involution `F∞` determines the archimedean Gamma factor
of a motive at a real place, and a pure Hodge structure alone determines it at a complex place.
This file records both factors as lists of shifted Gamma factors with natural exponents, and
computes the meromorphic orders of their products at the integers.

## Main definitions

* `TauCeti.Hodge.ArchimedeanRealization.hodgeGammaFactors`: the factor list at a real place.
* `TauCeti.Hodge.HodgeStructureOn.complexHodgeGammaFactors`: the factor list at a complex place.

## Main results

* `TauCeti.Hodge.ArchimedeanRealization.meromorphicOrderAt_hodgeGammaFactor_hodgeGammaFactors`:
  at an integer `m`, the real-place product has order `-gammaPoleOrder` of its list.
* `TauCeti.Hodge.HodgeStructureOn.meromorphicOrderAt_hodgeGammaFactor_complexHodgeGammaFactors`:
  the same for the complex-place product.

## References

* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Sympos. Pure Math. 33,
  part 2 (1979), §5.3.
-/

public section

namespace TauCeti.Hodge

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {w : ℤ}

namespace ArchimedeanRealization

variable [FiniteDimensional ℂ W]

/-- The real-place factor list: a complex factor with shift `-a` and exponent `h^a` for each
Hodge index `a < w - a` with `h^a ≠ 0`, and for a diagonal index `2 a = w` the real factors with
shifts `-a` and `1 - a` and the two eigenspace dimensions of `F∞` as exponents. -/
noncomputable def hodgeGammaFactors (A : ArchimedeanRealization W ω w) :
    List (ShiftedGamma × ℕ) :=
  A.hodge.finite_setOf_hodgeNumber_ne_zero.toFinset.toList.flatMap fun a =>
    if a < w - a then [(.complex (-a), A.hodge.hodgeNumber a)]
    else if 2 * a = w then
      [(.real (-a), A.diagonalMultiplicity a 0), (.real (1 - a), A.diagonalMultiplicity a 1)]
    else []

/-- The real-place factor list runs over the Hodge indices with nonzero Hodge number. -/
theorem hodgeGammaFactors_def (A : ArchimedeanRealization W ω w) :
    A.hodgeGammaFactors =
      A.hodge.finite_setOf_hodgeNumber_ne_zero.toFinset.toList.flatMap fun a =>
        if a < w - a then [(.complex (-a), A.hodge.hodgeNumber a)]
        else if 2 * a = w then
          [(.real (-a), A.diagonalMultiplicity a 0), (.real (1 - a), A.diagonalMultiplicity a 1)]
        else [] :=
  (rfl)

/-- At an integer `m`, the real-place Gamma factor has meromorphic order minus the pole count of
its factor list. -/
theorem meromorphicOrderAt_hodgeGammaFactor_hodgeGammaFactors (A : ArchimedeanRealization W ω w)
    (m : ℤ) :
    meromorphicOrderAt (hodgeGammaFactor A.hodgeGammaFactors) (m : ℂ) =
      (-(gammaPoleOrder A.hodgeGammaFactors m : ℤ) : WithTop ℤ) :=
  meromorphicOrderAt_hodgeGammaFactor _ m

end ArchimedeanRealization

namespace HodgeStructureOn

/-- The complex-place factor list: a complex factor with shift `-min a (w - a)` and exponent
`h^a` for each Hodge index `a` with `h^a ≠ 0`. -/
noncomputable def complexHodgeGammaFactors (H : HodgeStructureOn W ω w) :
    List (ShiftedGamma × ℕ) :=
  H.finite_setOf_hodgeNumber_ne_zero.toFinset.toList.map fun a =>
    (.complex (-min a (w - a)), H.hodgeNumber a)

/-- The complex-place factor list runs over the Hodge indices with nonzero Hodge number. -/
theorem complexHodgeGammaFactors_def (H : HodgeStructureOn W ω w) :
    H.complexHodgeGammaFactors =
      H.finite_setOf_hodgeNumber_ne_zero.toFinset.toList.map fun a =>
        (.complex (-min a (w - a)), H.hodgeNumber a) :=
  (rfl)

/-- At an integer `m`, the complex-place Gamma factor has meromorphic order minus the pole count
of its factor list. -/
theorem meromorphicOrderAt_hodgeGammaFactor_complexHodgeGammaFactors (H : HodgeStructureOn W ω w)
    (m : ℤ) :
    meromorphicOrderAt (hodgeGammaFactor H.complexHodgeGammaFactors) (m : ℂ) =
      (-(gammaPoleOrder H.complexHodgeGammaFactors m : ℤ) : WithTop ℤ) :=
  meromorphicOrderAt_hodgeGammaFactor _ m

end HodgeStructureOn

end TauCeti.Hodge
