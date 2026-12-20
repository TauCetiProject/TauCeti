/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.Reduction
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Equalizer
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Unramified torsion of an abelian scheme

Let `A` be an abelian scheme over `S` and `n` an integer invertible on `S`. Multiplication by `n`
on `A` is étale (`TauCeti.AlgebraicGeometry.AbelianScheme.etale_mulBy_left_of_isUnit`), so two
points of `A` killed by `n`, with values in a connected scheme, are equal as soon as they agree
somewhere. In particular a section of `A` over a ring with connected spectrum, for example a
local ring, that is killed by `n` and vanishes at one point of the base is zero: the torsion of
order invertible on the base is unramified.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.eq_of_zpow_eq_one_of_comp_eq`: two points killed by
  `n`, with values in a connected `Z`, that agree after composition with some `W ⟶ Z`, `W`
  nonempty, are equal.
* `eq_one_of_zpow_eq_one_of_restrictIntegralPointsHom_eq_one`, in the namespace
  `TauCeti.AlgebraicGeometry.AbelianScheme`: over a ring `R` with connected spectrum, for example
  a local ring, in which `n` is a unit, a section killed by `n` whose restriction to some nonzero
  `R`-algebra `K` is the zero section is the zero section.

## References

* J. S. Milne, *Abelian Varieties*, I.7.2.
* The Stacks Project, Tag 024T.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S : Scheme.{u}} (A : AbelianScheme S) {n : ℤ}

/-- **Torsion points of invertible order that agree somewhere are equal.** Let `A` be an abelian
scheme over `S`, `n` an integer invertible on `S`, and `Z` a connected scheme over `S`. Two points
of `A` with values in `Z` that are killed by `n`, and that agree after composition with some
`q : W ⟶ Z` with `W` nonempty, are equal. -/
theorem eq_of_zpow_eq_one_of_comp_eq (hn : IsUnit (n : Γ(S, ⊤))) {Z : Over S}
    [PreconnectedSpace Z.left] {x y : Z ⟶ A.toOver} (hx : x ^ n = 1) (hy : y ^ n = 1)
    {W : Over S} [Nonempty W.left] (q : W ⟶ Z) (hq : q ≫ x = q ≫ y) : x = y := by
  have : Etale (𝟙 A.toOver ^ n).left := A.mulBy_eq_zpow n ▸ A.etale_mulBy_left_of_isUnit hn
  exact GroupScheme.eq_of_zpow_eq_one_of_comp_eq hx hy q hq

/-- **Torsion of invertible order is unramified.** Let `A` be an abelian scheme over a ring `R`
with connected spectrum, for example a local ring, and `n` an integer that is a unit of `R`. A
section `x` of `A` with `x ^ n = 1` whose restriction to some nonzero `R`-algebra `K` is the unit
section is the unit section. -/
theorem eq_one_of_zpow_eq_one_of_restrictIntegralPointsHom_eq_one {R : Type u} [CommRing R]
    [PreconnectedSpace (PrimeSpectrum R)] (A : AbelianScheme (Spec (.of R))) {n : ℤ}
    (hn : IsUnit (n : R)) {x : 𝟙_ (Over (Spec (.of R))) ⟶ A.toOver} (hx : x ^ n = 1)
    (K : Type u) [CommRing K] [Nontrivial K] [Algebra R K]
    (hK : GroupScheme.restrictIntegralPointsHom A.toOver K x = 1) : x = 1 := by
  have hn' : IsUnit (n : Γ(Spec (.of R), ⊤)) :=
    (CommRingCat.isUnit_intCast_ΓSpec_iff (.of R) n).2 hn
  -- the underlying spaces of the unit object and of `Spec K` are prime spectra, by definition
  have : PreconnectedSpace (𝟙_ (Over (Spec (.of R)))).left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  have : Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum K))
  refine A.eq_of_zpow_eq_one_of_comp_eq hn' hx (one_zpow n)
    (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))))) ?_
  rw [MonObj.comp_one, ← hK]
  apply Over.OverMorphism.ext
  simp

end TauCeti.AlgebraicGeometry.AbelianScheme
