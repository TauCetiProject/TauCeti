/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.KatzMazur.Rescale
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank

/-!
# The Katz–Mazur group schemes as finite locally free group schemes

Let `R` be a commutative ring, `n` a nonzero natural number and `ε` a unit of `R`. This file bundles
the Katz–Mazur group scheme

```text
  T_ε = ⨿_{0 ≤ i < n} Spec R[X] / (X ^ n - ε ^ i)
```

as a finite locally free commutative group scheme over `R`, the category in which Cartier duality is
defined. It has rank `n ^ 2`, and depends only on `ε` modulo `n`-th powers of units. The Hopf
algebra, the points, and the extension `0 → μ_n → T_ε → ℤ/n → 0` are studied in the other files of
this directory.

## Main declarations

* `TauCeti.katzMazur n ε`: the group scheme `T_ε`.
* `TauCeti.finrank_katzMazur`: it has rank `n ^ 2`.
* `TauCeti.katzMazurIso`: the isomorphism `T_ε ≅ T_{ε u ^ n}`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Interlude 8.7.
* R. Schoof, *Abelian varieties over cyclotomic fields with good reduction everywhere*,
  Math. Ann. 325 (2003), §2.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti

universe u

noncomputable section

open KatzMazurGroup

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R] (n : ℕ) [NeZero n] (ε : Rˣ)

/-- The **Katz–Mazur group scheme** `T_ε = ⨿_{0 ≤ i < n} Spec R[X] / (X ^ n - ε ^ i)`, as a finite
locally free commutative affine group scheme over `R`.

The body is exposed so that homomorphisms from and to `T_ε` can be given by homomorphisms of Hopf
algebras, without transport. -/
@[expose]
def katzMazur : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).functor.obj (op (.of R (coordinateRing n ε)))

/-- The group scheme `T_ε` is the spectrum of the Hopf algebra `KatzMazurGroup.coordinateRing`. -/
def katzMazurCompιIso :
    (katzMazur n ε).obj.obj ≅
      (hopfSpec (CommRingCat.of R)).obj (op (.of R (coordinateRing n ε))) :=
  (functorCompιIso R).app (op (.of R (coordinateRing n ε)))

/-- The identification of `T_ε` with the spectrum of its Hopf algebra is a component of the natural
isomorphism `functorCompιIso`. -/
theorem katzMazurCompιIso_hom :
    (katzMazurCompιIso n ε).hom =
      (functorCompιIso R).hom.app (op (.of R (coordinateRing n ε))) :=
  (rfl)

/-- The coordinate Hopf algebra of `T_ε` is `KatzMazurGroup.coordinateRing`. -/
def coordinateHopfAlgebraKatzMazurIso :
    FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R (katzMazur n ε) ≅
      .of R (coordinateRing n ε) :=
  ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).unitIso.app (op (.of R (coordinateRing n ε)))).unop

/-- The identification of the coordinate Hopf algebra of `T_ε` comes from the unit of the
anti-equivalence between Hopf algebras and group schemes. -/
theorem coordinateHopfAlgebraKatzMazurIso_hom :
    (coordinateHopfAlgebraKatzMazurIso n ε).hom =
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).unit.app (op (.of R (coordinateRing n ε)))).unop :=
  (rfl)

/-- **The Katz–Mazur group scheme** `T_ε` **has rank** `n ^ 2`. -/
theorem finrank_katzMazur (x : PrimeSpectrum R) :
    (katzMazur n ε).obj.obj.X.hom.finrank x = n ^ 2 := by
  have := x.nontrivial
  let e := CommHopfAlgCat.ofIso ((forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat R)
    (CommHopfAlgCat R)).mapIso (coordinateHopfAlgebraKatzMazurIso n ε))
  rw [FiniteLocallyFreeCommAffineGroupSchemeCat.finrank_eq_rankAtStalk_coordinateHopfAlgebra]
  have h : Module.rankAtStalk (R := R) (coordinateRing n ε) x = n ^ 2 := by
    rw [Module.rankAtStalk_eq_finrank_of_free, finrank_coordinateRing, Pi.natCast_apply,
      Nat.cast_id]
  exact (congrFun (Module.rankAtStalk_eq_of_equiv e.toAlgEquiv.toLinearEquiv) x).trans h

variable {n ε}

/-- For `ε' = ε u ^ n`, the isomorphism `T_ε ≅ T_ε'` given on points by `(i, s) ↦ (i, u ^ i s)`. -/
def katzMazurIso {ε' u : Rˣ} (h : ε' = ε * u ^ n) : katzMazur n ε ≅ katzMazur n ε' :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).functor.mapIso
      (ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk (rescaleEquiv h))).op

/-- The isomorphism `T_ε ≅ T_ε'` is the spectrum of `KatzMazurGroup.rescaleEquiv`. -/
theorem katzMazurIso_hom {ε' u : Rˣ} (h : ε' = ε * u ^ n) :
    (katzMazurIso h).hom =
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
            (rescaleEquiv h).toBialgHom).op :=
  (rfl)

end

end TauCeti
