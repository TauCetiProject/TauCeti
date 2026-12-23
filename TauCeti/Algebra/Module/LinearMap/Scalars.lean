/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import TauCeti.Algebra.Group.Action.Opposite

/-!
# Scalar actions on linear maps

A linear map into an algebra carries the left and compatible right actions of the
ground ring to multiplication on the corresponding side by the image of the scalar.
-/

public section

namespace LinearMap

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
  rw [TauCeti.IsScalarTower.op_smul_eq_smul, map_smul_eq_ofId_mul, Algebra.ofId_apply,
    Algebra.commutes]

end LinearMap
