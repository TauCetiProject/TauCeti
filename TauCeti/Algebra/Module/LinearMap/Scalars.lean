/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import TauCeti.Algebra.Group.Action.Opposite

/-!
# Scalar actions and extension of scalars for linear maps

A linear map into an algebra carries the left and compatible right actions of the
ground ring to multiplication on the corresponding side by the image of the scalar.

When the algebra map from `R` to `S` is surjective, every `R`-linear map between
`S`-modules is `S`-linear. Restriction of scalars is inverse to this extension.
-/

public section

namespace LinearMap

section Action

open MulOpposite

variable {k V A : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [Semiring A] [Algebra k A] (g : V →ₗ[k] A)

/-- The scalar action on the source maps to left multiplication by a scalar. -/
theorem map_smul_eq_ofId_mul (s : k) (x : V) :
    g (s • x) = Algebra.ofId k A s * g x := by
  rw [map_smul, Algebra.smul_def, Algebra.ofId_apply]

/-- The opposite scalar action maps to right multiplication by a scalar. -/
theorem map_op_smul_eq_mul_ofId [MulAction kᵐᵒᵖ V] [IsScalarTower k kᵐᵒᵖ V] (s : k) (x : V) :
    g (op s • x) = g x * Algebra.ofId k A s := by
  rw [IsScalarTower.op_smul_eq_smul, map_smul_eq_ofId_mul, Algebra.ofId_apply,
    Algebra.commutes]

end Action

variable {R S M N : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  (h : Function.Surjective (algebraMap R S))

/-- Restricting scalars after extension along a surjective algebra map recovers the
original linear map. -/
@[simp]
theorem restrictScalars_extendScalarsOfSurjective (f : M →ₗ[R] N) :
    (f.extendScalarsOfSurjective h).restrictScalars R = f := by
  ext x
  rw [restrictScalars_apply, extendScalarsOfSurjective_apply]

/-- The inverse of extension along a surjective algebra map is restriction of scalars. -/
@[simp]
theorem extendScalarsOfSurjectiveEquiv_symm_apply (f : M →ₗ[S] N) :
    (extendScalarsOfSurjectiveEquiv h).symm f = f.restrictScalars R := by
  apply (extendScalarsOfSurjectiveEquiv (M := M) (N := N) h).symm_apply_eq.mpr
  exact restrictScalars_injective R
    (restrictScalars_extendScalarsOfSurjective h (f.restrictScalars R)).symm

end LinearMap
