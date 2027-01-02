/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Bialgebra.Hom.TripleProduct
public import TauCeti.AlgebraicGeometry.AffineScheme.Monomorphism

/-!
# Unique coordinates for a product in an affine monoid

Consider three morphisms from affine schemes to an affine monoid. If the map that multiplies their
values is a monomorphism of schemes, then the three factors of a product are unique over every
commutative algebra.

The algebraic statement allows a commutative semiring as base. The source and target of the
coordinate map must be commutative rings for `Spec`.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv

universe u

namespace AlgHom

variable {R : Type*} {H A₁ A₂ A₃ : Type u} [CommSemiring R] [CommRing H] [Bialgebra R H]
  [CommRing A₁] [Algebra R A₁] [CommSemiring A₂] [Algebra R A₂] [CommSemiring A₃] [Algebra R A₃]
  (f₁ : H →ₐ[R] A₁) (f₂ : H →ₐ[R] A₂) (f₃ : H →ₐ[R] A₃)

/-- If the multiplication map given by three algebra maps `f₁`, `f₂` and `f₃` out of a commutative
bialgebra is a monomorphism of schemes, then the three points in a product of composites with
`f₁`, `f₂` and `f₃` are unique, over any commutative algebra. -/
theorem injective_toConv_comp_mul_mul_of_mono_specMap
    [Mono (Spec.map (CommRingCat.ofHom (tripleCoordinateMap f₁ f₂ f₃).toRingHom))]
    (A : Type*) [CommSemiring A] [Algebra R A] :
    Function.Injective fun q : (A₁ →ₐ[R] A) × (A₂ →ₐ[R] A) × (A₃ →ₐ[R] A) ↦
      toConv (q.1.comp f₁) * toConv (q.2.1.comp f₂) * toConv (q.2.2.comp f₃) :=
  (injective_toConv_comp_mul_mul_iff f₁ f₂ f₃).mpr
    ((tripleCoordinateMap f₁ f₂ f₃).comp_left_injective_of_mono_specMap A)

end AlgHom
