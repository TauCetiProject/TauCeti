/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable

/-!
# Images of separable elements under homomorphisms

The image of a separable element under any algebra homomorphism over a field is separable: the
minimal polynomial of the image divides that of the element. Mathlib's `IsSeparable.map` asks for
the homomorphism to be injective, which is not needed for this direction. More generally, a ring
homomorphism that is compatible with a homomorphism of the base rings preserves separability.

## Main results

* `IsSeparable.algHom`: the image of a separable element under an algebra homomorphism is
  separable.
* `IsSeparable.map_of_comp_eq`: the image of a separable element under a ring homomorphism that is
  compatible with a homomorphism from the base ring to a field is separable.
-/

public section

/-- **The image of a separable element under a change of base ring is separable.** Let `A` be an
algebra over a commutative ring `F`, let `B` be an algebra over a field `K`, and let `ψ : A →+* B`
be compatible with a homomorphism `φ : F →+* K`. If `x` is separable over `F`, then `ψ x` is
separable over `K`. This is the analogue of `IsIntegral.map_of_comp_eq`. -/
theorem IsSeparable.map_of_comp_eq {F K A B : Type*} [CommRing F] [Field K] [Ring A] [Ring B]
    [Algebra F A] [Algebra K B] (φ : F →+* K) (ψ : A →+* B)
    (h : (algebraMap K B).comp φ = ψ.comp (algebraMap F A)) {x : A} (hx : IsSeparable F x) :
    IsSeparable K (ψ x) := by
  refine (Polynomial.Separable.map (f := φ) hx).of_dvd (minpoly.dvd _ _ ?_)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, h, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, minpoly.aeval, map_zero]

/-- **The image of a separable element under an algebra homomorphism is separable.** For a field
`F` and an `F`-algebra homomorphism `f : A →ₐ[F] B`, the element `f x` is a root of
`minpoly F x`, so its minimal polynomial divides that of `x`. Unlike `IsSeparable.map`, `f` need
not be injective. -/
protected theorem IsSeparable.algHom {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A]
    [Algebra F B] (f : A →ₐ[F] B) {x : A} (h : IsSeparable F x) : IsSeparable F (f x) :=
  h.map_of_comp_eq (RingHom.id F) (f : A →+* B) (by rw [RingHom.comp_id, f.comp_algebraMap])
