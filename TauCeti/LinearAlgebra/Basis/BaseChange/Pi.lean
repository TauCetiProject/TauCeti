/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# The coordinate map of a finite basis as a base change

Let `b` be a basis of an `R`-module `M`, indexed by a finite type `κ`, and let `A` be a commutative
`R`-algebra. The map `M → A^κ` which sends a vector to the images in `A` of its coordinates exhibits
`A^κ` as the base change of `M`. So an `R`-linear map `θ` from `M` to an `A`-module extends uniquely
to an `A`-linear map on `A^κ`, by Mathlib's `IsBaseChange.lift` and `IsBaseChange.algHom_ext`. The
extension sends `x` to `∑ k, x k • θ (b k)`.

## Main definitions

* `Module.Basis.coordinateMap`: the map `M → A^κ`.

## Main results

* `Module.Basis.isBaseChange_coordinateMap`: it is a base change.
* `Module.Basis.isBaseChange_coordinateMap_lift`,
  `Module.Basis.isBaseChange_coordinateMap_lift_apply`: the extension of a linear map in terms of
  the standard basis of `A^κ` and in coordinates.
-/

public section

namespace Module.Basis

variable {κ R M : Type*} [Finite κ] [CommSemiring R] [AddCommMonoid M] [Module R M]
  (b : Basis κ R M) (A : Type*) [CommSemiring A] [Algebra R A]

/-- The map which sends a vector of a module with the finite basis `b` to the images in `A` of its
coordinates. -/
noncomputable def coordinateMap : M →ₗ[R] (κ → A) :=
  (Algebra.linearMap R A).compLeft κ ∘ₗ b.equivFun.toLinearMap

@[simp]
theorem coordinateMap_apply (m : M) (k : κ) :
    b.coordinateMap A m k = algebraMap R A (b.repr m k) := by
  simp [coordinateMap]

/-- For a basis over `ℤ` the coordinate map casts the coordinates. -/
theorem coordinateMap_int {Y : Type*} [AddCommGroup Y] (b : Basis κ ℤ Y) (A : Type*) [CommRing A]
    (y : Y) : b.coordinateMap A y = fun k ↦ (b.repr y k : A) := by
  ext
  simp

/-- The coordinate map sends the vectors of the basis to the standard basis. -/
theorem coordinateMap_self [DecidableEq κ] (k : κ) :
    b.coordinateMap A (b k) = Pi.single k 1 := by
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm, apply_ite (algebraMap R A)]

/-- **The coordinate map of a finite basis is a base change.** -/
theorem isBaseChange_coordinateMap : IsBaseChange A (b.coordinateMap A) := by
  rw [coordinateMap]
  exact (IsBaseChange.finitePow κ (.linearMap R A)).comp_equiv b.equivFun _

variable {A} {V : Type*} [AddCommMonoid V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- The extension of `θ` to `A^κ` is the linear map with the values `θ (b k)` on the standard
basis. -/
theorem isBaseChange_coordinateMap_lift (θ : M →ₗ[R] V) :
    (b.isBaseChange_coordinateMap A).lift θ =
      (Pi.basisFun A κ).constr A fun k ↦ θ (b k) := by
  classical
  refine (Pi.basisFun A κ).ext fun k ↦ ?_
  rw [Basis.constr_basis, Pi.basisFun_apply, ← b.coordinateMap_self, IsBaseChange.lift_eq]

/-- The extension of `θ` to `A^κ` in coordinates. -/
theorem isBaseChange_coordinateMap_lift_apply [Fintype κ] (θ : M →ₗ[R] V) (x : κ → A) :
    (b.isBaseChange_coordinateMap A).lift θ x = ∑ k, x k • θ (b k) := by
  rw [isBaseChange_coordinateMap_lift, Basis.constr_apply_fintype]
  simp

end Module.Basis
