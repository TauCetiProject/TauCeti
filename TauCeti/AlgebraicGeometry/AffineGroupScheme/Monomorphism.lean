/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# Monomorphisms of affine group schemes over a field are closed immersions

A homomorphism of affine group schemes over a field is a monomorphism of group schemes exactly
when its underlying morphism of schemes is a closed immersion (Milne, Theorem 5.34). No
reducedness or finiteness hypothesis is needed: the statement covers nonreduced group schemes such
as `μ_p` and `α_p` in characteristic `p`.

Over an arbitrary commutative base ring, the morphism of Hopf spectra induced by a morphism `f` of
commutative Hopf algebras is a monomorphism of group schemes exactly when `f` is an epimorphism of
commutative Hopf algebras. Here monomorphisms are tested against all group schemes over the base,
not only affine ones. Over a field, epimorphisms of commutative Hopf algebras are surjective
(`CommHopfAlgCat.Hom.epi_iff_surjective`), and surjectivity of the coordinate map is the
closed-immersion condition.

## Main declarations

* `CommHopfAlgCat.Hom.mono_hopfSpec_map_iff_epi`: a morphism of Hopf spectra is a monomorphism
  of group schemes exactly when its coordinate map is an epimorphism of commutative Hopf algebras.
* `CommHopfAlgCat.Hom.mono_hopfSpec_map_iff_isClosedImmersion`: over a field, a morphism of
  Hopf spectra is a monomorphism of group schemes exactly when it is a closed immersion.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 5.34.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §15.3.
-/

public section

open CategoryTheory Opposite

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.CommHopfAlgCat

open AlgebraicGeometry

universe u

/-- The morphism of Hopf spectra induced by a morphism `f` of commutative Hopf algebras is a
monomorphism of group schemes exactly when `f` is an epimorphism of commutative Hopf algebras.
Monomorphisms are tested against all group schemes over the base, not only affine ones. -/
theorem mono_hopfSpec_map_iff_epi {S : CommRingCat.{u}} {A B : _root_.CommHopfAlgCat.{u} S}
    (f : A ⟶ B) : Mono ((hopfSpec S).map f.op) ↔ Epi f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Mono f.op := (hopfSpec S).mono_of_mono_map h
    exact unop_epi_of_mono f.op
  · have : Epi (CommRingCat.ofHom f.hom.toAlgHom.toRingHom) :=
      f.epi_ofHom_iff_kernelHopfIdeal_eq_augmentation.mpr f.kernelHopfIdeal_eq_augmentation_of_epi
    have : Mono ((hopfSpec S).map f.op).hom.hom.left := by
      rw [hopfSpec_map_hom_hom_left]
      exact Scheme.Spec.map_mono (CommRingCat.ofHom f.hom.toAlgHom.toRingHom).op
    exact (Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S)).mono_of_mono_map this

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}

/-- **A homomorphism of affine group schemes over a field is a monomorphism exactly when it is a
closed immersion.** Neither group scheme need be reduced or of finite type, and monomorphisms are
tested against all group schemes over the field. -/
theorem mono_hopfSpec_map_iff_isClosedImmersion (f : H ⟶ K) :
    Mono ((hopfSpec (CommRingCat.of k)).map f.op) ↔
      IsClosedImmersion ((hopfSpec (CommRingCat.of k)).map f.op).hom.hom.left := by
  rw [isClosedImmersion_hopfSpec_map_iff, mono_hopfSpec_map_iff_epi, epi_iff_surjective]

end CommHopfAlgCat.Hom
