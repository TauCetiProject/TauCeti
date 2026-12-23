/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Coordinates along a basis of the other side of a perfect pairing

Let `p` be a perfect pairing between `M` and `N`, and let `b` be a basis of `N`. A vector of `M` is
the same as a linear form on `N`, hence the same as the family of its values on `b`. This file
records the resulting linear equivalence `M ≃ (J → R)`. The basis may be infinite; for a finite
basis these are the coordinates in the left dual basis `LinearMap.leftDualBasis`.

For the pairing of a root datum this writes the characters of a split torus in the coordinates of
the torus which a basis of the cocharacter lattice gives: the character `x` is the monomial with the
exponents `p.basisCoordinates b x`.

## Main definitions

* `LinearMap.basisCoordinates`: the coordinates `j ↦ p x (b j)` of the vectors `x` of `M`.
-/

public section

namespace LinearMap

open Module

variable {R M N J : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] (b : Basis J R N)

/-- The coordinates of the vectors of `M` along a basis `b` of `N`, for a perfect pairing `p`: the
vector `x` has the coordinate `p x (b j)` at `j`. -/
noncomputable def basisCoordinates : M ≃ₗ[R] (J → R) :=
  p.toPerfPair ≪≫ₗ (b.constr R).symm

/-- The coordinate of `x` at `j` is the pairing of `x` with the `j`-th basis vector. -/
@[simp]
theorem basisCoordinates_apply (x : M) (j : J) : p.basisCoordinates b x j = p x (b j) := by
  simp [basisCoordinates]

/-- The vector with the coordinates `f` pairs with the `j`-th basis vector to `f j`. -/
@[simp]
theorem apply_basisCoordinates_symm (f : J → R) (j : J) :
    p ((p.basisCoordinates b).symm f) (b j) = f j := by
  rw [← basisCoordinates_apply, LinearEquiv.apply_symm_apply]

end LinearMap
