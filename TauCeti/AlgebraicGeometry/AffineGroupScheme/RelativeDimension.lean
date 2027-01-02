/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Kaehler
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# The relative dimension of a smooth affine group scheme

A smooth affine group scheme `G` over a commutative ring `R` is smooth of relative dimension `n`
exactly when its cotangent space at the identity, a finite projective `R`-module, has rank `n` at
every prime of `R`. So the relative dimension is read off at the identity section. Geometrically, a
point `g` of `G` gives a rational point of the base change of `G` to the residue field of `g`, and
translation by this rational point carries a neighbourhood of the identity of this fibre to a
neighbourhood of the point. Algebraically, the differentials of the coordinate ring are the base
change of the cotangent space at the identity.

## Main results

* `TauCeti.smoothOfRelativeDimension_hopfSpec_iff`: the criterion for the Hopf spectrum of a
  commutative Hopf algebra.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé II, §4.11 (the invariant
  differentials of a group scheme).
* The Stacks Project, Tag 047I (the differentials of a group scheme).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti

/-- **The relative dimension of an affine group scheme is the rank of its cotangent space at the
identity.** The Hopf spectrum `G` of `H` is smooth of relative dimension `n` over `R` if and only if
`H` is smooth and the cotangent space of `G` at the identity has rank `n` at every prime of `R`. -/
theorem smoothOfRelativeDimension_hopfSpec_iff {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} {n : ℕ} :
    SmoothOfRelativeDimension n ((hopfSpec (CommRingCat.of R)).obj (op H)).X.hom ↔
      Algebra.Smooth R H ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (Bialgebra.CotangentSpace R H) p = n := by
  rw [hopfSpec_obj_X_hom, MorphismProperty.cancel_left_of_respectsIso
      (P := @SmoothOfRelativeDimension n) (eqToHom (hopfSpec_obj_X_left R H)),
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact HopfAlgebra.locally_isStandardSmoothOfRelativeDimension_algebraMap_iff

end TauCeti
