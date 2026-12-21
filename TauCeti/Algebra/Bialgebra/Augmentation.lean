/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic

/-!
# The augmentation point of a commutative bialgebra

The counit of a commutative bialgebra over an integral domain defines a point of its prime
spectrum. For a Hopf algebra over a field, this is the identity point of the represented affine
group.

## Main declarations

* `TauCeti.Bialgebra.augmentationPoint`: the point of the affine spectrum defined by the counit.
* `BialgHom.comap_augmentationPoint`: a morphism of commutative bialgebras pulls the augmentation
  point of its target back to that of its source.
-/

public section

open AlgebraicGeometry

namespace TauCeti.Bialgebra

universe u v

variable (k : Type u) [CommRing k] [IsDomain k]
variable (H : Type v) [CommRing H] [Bialgebra k H]

/-- The point of `Spec H` defined by the counit of a commutative bialgebra over an integral
domain. For a Hopf algebra over a field, this is the identity point of the represented affine
group. -/
abbrev augmentationPoint : Spec (CommRingCat.of H) :=
  AlgHom.kernelPoint (_root_.Bialgebra.counitAlgHom k H)

end TauCeti.Bialgebra

namespace BialgHom

variable {k : Type*} [CommRing k] [IsDomain k]
variable {H K : Type*} [CommRing H] [CommRing K] [Bialgebra k H] [Bialgebra k K]

/-- A morphism of commutative bialgebras pulls the augmentation point of its target back to the
augmentation point of its source, because it preserves counits. For Hopf algebras over a field,
a homomorphism of affine groups maps the identity point to the identity point. -/
theorem comap_augmentationPoint (f : H →ₐc[k] K) :
    PrimeSpectrum.comap (f : H →+* K) (TauCeti.Bialgebra.augmentationPoint k K) =
      TauCeti.Bialgebra.augmentationPoint k H :=
  (AlgHom.comap_kernelPoint (Bialgebra.counitAlgHom k K) (f : H →ₐ[k] K)).trans
    (congrArg AlgHom.kernelPoint (counitAlgHom_comp f))

end BialgHom
