/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs

/-!
# Coordinates of weights along a basis of the coweights

Let `P` be a root pairing between `M` and `N`, and let `b` be a basis of `N`. Since the pairing is
perfect, a vector of `M` is the same as a linear form on `N`, hence the same as the family of its
values on `b`. This file records the resulting linear equivalence `M ≃ (J → R)`.

For a root datum this writes the characters of a split torus in the coordinates of the torus which
a basis of the cocharacter lattice gives: the character `x` is the monomial with the exponents
`RootPairing.characterCoordinates P b x`.

## Main definitions

* `RootPairing.characterCoordinates`: the coordinates `j ↦ ⟨x, b j⟩` of the vectors of `M`.
-/

public section

namespace RootPairing

open Module

variable {ι R M N J : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (b : Basis J R N)

/-- The coordinates of the vectors of `M` along a basis `b` of `N`: the vector `x` has the
coordinate `⟨x, b j⟩` at `j`. This is an equivalence because the pairing is perfect. -/
noncomputable def characterCoordinates : M ≃ₗ[R] (J → R) :=
  P.toLinearMap.toPerfPair ≪≫ₗ (b.constr R).symm

/-- The coordinate of `x` at `j` is the pairing of `x` with the `j`-th basis vector. -/
@[simp]
theorem characterCoordinates_apply (x : M) (j : J) :
    P.characterCoordinates b x j = P.toLinearMap x (b j) := by
  simp [characterCoordinates]

/-- The vector with the coordinates `f` pairs with the `j`-th basis vector to `f j`. -/
@[simp]
theorem toLinearMap_characterCoordinates_symm_apply (f : J → R) (j : J) :
    P.toLinearMap ((P.characterCoordinates b).symm f) (b j) = f j := by
  rw [← characterCoordinates_apply, LinearEquiv.apply_symm_apply]

end RootPairing
