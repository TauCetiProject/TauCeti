/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable

/-!
# Images of separable elements under algebra homomorphisms

The image of a separable element under any algebra homomorphism over a field is separable: the
minimal polynomial of the image divides that of the element. Mathlib's `IsSeparable.map` asks for
the homomorphism to be injective, which is not needed for this direction.

## Main results

* `IsSeparable.algHom`: the image of a separable element under an algebra homomorphism is
  separable.
-/

public section

/-- **The image of a separable element under an algebra homomorphism is separable.** For a field
`F` and an `F`-algebra homomorphism `f : A →ₐ[F] B`, the element `f x` is a root of
`minpoly F x`, so its minimal polynomial divides that of `x`. Unlike `IsSeparable.map`, `f` need
not be injective. -/
protected theorem IsSeparable.algHom {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A]
    [Algebra F B] (f : A →ₐ[F] B) {x : A} (h : IsSeparable F x) : IsSeparable F (f x) :=
  h.of_dvd <| minpoly.dvd F _ <| by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
