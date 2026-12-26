/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-!
# Points of formally smooth affine monoids

Let `G = Spec H` be a formally smooth affine monoid over a commutative ring `R`. The points of `G`
lift along each surjective homomorphism of `R`-algebras whose kernel is nilpotent. This is the
infinitesimal lifting property of `H`, stated for the homomorphism `G(A) → G(B)` of monoids of
points.

## Main results

* `AlgHom.mapValue_surjective_of_formallySmooth`: the homomorphism `G(A) → G(B)` is surjective.
-/

public section

variable {R H A B : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [Algebra.FormallySmooth R H]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Let `φ : A → B` be a surjective homomorphism of `R`-algebras with a nilpotent kernel. If `H` is
formally smooth over `R`, then each `B`-point of `H` lifts to an `A`-point. -/
theorem AlgHom.mapValue_surjective_of_formallySmooth {φ : A →ₐ[R] B} (hφ : Function.Surjective φ)
    (hker : IsNilpotent (RingHom.ker (φ : A →+* B))) :
    Function.Surjective (AlgHom.mapValue (H := H) φ) :=
  AlgHom.mapValue_surjective fun x ↦ ⟨Algebra.FormallySmooth.liftOfSurjective x φ hφ hker,
    Algebra.FormallySmooth.comp_liftOfSurjective x φ hφ hker⟩
