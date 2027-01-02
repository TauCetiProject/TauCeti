/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Kaehler
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.RingTheory.Smooth.CotangentRank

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

* `TauCeti.HopfAlgebra.locally_isStandardSmoothOfRelativeDimension_algebraMap_iff`: the criterion
  for a commutative Hopf algebra.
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

/-- **The relative dimension of a smooth affine group is the rank of its cotangent space at the
identity.** A commutative Hopf algebra `H` over `R` is locally standard smooth of relative dimension
`n` if and only if it is smooth and its cotangent space at the identity has rank `n` at every prime
of `R`. -/
theorem HopfAlgebra.locally_isStandardSmoothOfRelativeDimension_algebraMap_iff {R H : Type u}
    [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] {n : ℕ} :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap R H) ↔
      Algebra.Smooth R H ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (Bialgebra.CotangentSpace R H) p = n := by
  rw [RingHom.locally_isStandardSmoothOfRelativeDimension_algebraMap_iff]
  refine and_congr_right fun _ ↦ ?_
  have : Module.FaithfullyFlat R H := _root_.Bialgebra.faithfullyFlat_of_flat
  simp_rw [PrimeSpectrum.rankAtStalk_kaehlerDifferential]
  exact (PrimeSpectrum.comap_surjective_of_faithfullyFlat.forall
    (p := fun p ↦ Module.rankAtStalk (Bialgebra.CotangentSpace R H) p = n)).symm

/-- **The relative dimension of an affine group scheme is the rank of its cotangent space at the
identity.** The Hopf spectrum `G` of `H` is smooth of relative dimension `n` over `R` if and only if
`H` is smooth and the cotangent space of `G` at the identity has rank `n` at every prime of `R`. -/
theorem smoothOfRelativeDimension_hopfSpec_iff {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} {n : ℕ} :
    SmoothOfRelativeDimension n ((hopfSpec (CommRingCat.of R)).obj (op H)).X.hom ↔
      Algebra.Smooth R H ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (Bialgebra.CotangentSpace R H) p = n := by
  rw [morphismProperty_hopfSpec_obj_X_hom_iff R (@SmoothOfRelativeDimension n) H,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact HopfAlgebra.locally_isStandardSmoothOfRelativeDimension_algebraMap_iff

end TauCeti
