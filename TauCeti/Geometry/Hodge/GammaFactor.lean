/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.ShiftedGamma
public import TauCeti.Geometry.Hodge.Dimension

/-!
# The archimedean Gamma factor of a Hodge structure

A pure Hodge structure with a real Betti involution `F∞` determines the archimedean Gamma factor
of a motive at a real place, and a pure Hodge structure alone determines it at a complex place.
This file records both factors as lists of shifted Gamma factors with natural exponents, and
computes the meromorphic orders of their products at the integers.

## Main definitions

* `TauCeti.Hodge.ArchimedeanRealization`: a pure Hodge structure on a finite-dimensional space
  with a complex-linear involution `F∞` that commutes with the conjugation and exchanges the
  Hodge pieces `p` and `w - p`.
* `TauCeti.Hodge.ArchimedeanRealization.diagonalMultiplicity`: the dimension of an eigenspace of
  `F∞` on a diagonal Hodge piece.
* `TauCeti.Hodge.ArchimedeanRealization.hodgeGammaFactors`: the factor list at a real place.
* `TauCeti.Hodge.HodgeStructureOn.complexHodgeGammaFactors`: the factor list at a complex place.

## Main results

* `TauCeti.Hodge.ArchimedeanRealization.gammaPoleOrder_hodge_analytic`: at an integer `m`, the
  real-place product has order `-gammaPoleOrder` of its list.
* `TauCeti.Hodge.HodgeStructureOn.gammaPoleOrder_complexHodge_analytic`: the same for the
  complex-place product.

## References

* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Sympos. Pure Math. 33,
  part 2 (1979), §5.3.
-/

public section

namespace TauCeti.Hodge

/-- A pure Hodge structure of weight `w` on a finite-dimensional space with a complex-linear
involution `F∞` that commutes with the conjugation and maps the Hodge piece `a` onto the Hodge
piece `w - a`. -/
structure ArchimedeanRealization (W : Type*) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ω : Conjugation W) (w : ℤ) where
  /-- The Hodge structure. -/
  hodge : HodgeStructureOn W ω w
  /-- The Betti involution `F∞`. -/
  FInfty : W ≃ₗ[ℂ] W
  /-- `F∞` is an involution. -/
  involutive : Function.Involutive FInfty
  /-- `F∞` commutes with the conjugation. -/
  commute : ∀ x, FInfty (ω.toEquiv x) = ω.toEquiv (FInfty x)
  /-- `F∞` maps the Hodge piece `a` onto the Hodge piece `w - a`. -/
  exchange : ∀ a, (hodge.piece a).map FInfty.toLinearMap = hodge.piece (w - a)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {w : ℤ}

namespace ArchimedeanRealization

variable [FiniteDimensional ℂ W]

/-- `F∞` applied twice is the identity. -/
@[simp]
theorem FInfty_FInfty (A : ArchimedeanRealization W ω w) (x : W) : A.FInfty (A.FInfty x) = x :=
  A.involutive x

/-- The dimension of the eigenspace of `F∞` for the eigenvalue `(-1) ^ (a + ε)` on the Hodge
piece `a`. -/
noncomputable def diagonalMultiplicity (A : ArchimedeanRealization W ω w) (a : ℤ) (ε : Fin 2) :
    ℕ :=
  Module.finrank ℂ ((A.hodge.piece a ⊓ LinearMap.ker
    (A.FInfty.toLinearMap - ((-1 : ℂ) ^ (a + ε.val)) • LinearMap.id)) : Submodule ℂ W)

/-- The diagonal multiplicity is the dimension of the eigenspace of `F∞` for `(-1) ^ (a + ε)`
on the Hodge piece `a`. -/
theorem diagonalMultiplicity_def (A : ArchimedeanRealization W ω w) (a : ℤ) (ε : Fin 2) :
    A.diagonalMultiplicity a ε = Module.finrank ℂ ((A.hodge.piece a ⊓ LinearMap.ker
      (A.FInfty.toLinearMap - ((-1 : ℂ) ^ (a + ε.val)) • LinearMap.id)) : Submodule ℂ W) :=
  (rfl)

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
theorem gammaPoleOrder_hodge_analytic (A : ArchimedeanRealization W ω w) (m : ℤ) :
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
theorem gammaPoleOrder_complexHodge_analytic (H : HodgeStructureOn W ω w) (m : ℤ) :
    meromorphicOrderAt (hodgeGammaFactor H.complexHodgeGammaFactors) (m : ℂ) =
      (-(gammaPoleOrder H.complexHodgeGammaFactors m : ℤ) : WithTop ℤ) :=
  meromorphicOrderAt_hodgeGammaFactor _ m

end HodgeStructureOn

end TauCeti.Hodge
