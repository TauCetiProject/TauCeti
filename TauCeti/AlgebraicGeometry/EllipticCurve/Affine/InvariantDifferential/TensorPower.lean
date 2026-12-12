/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
public import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic

/-!
# Change of frame for tensor powers of the invariant differential

Over the function field of an elliptic curve, the invariant differential generates the line
of differentials. Scaling its basis by a unit scales the coordinate of its `k`-fold tensor
by the reciprocal of the `k`-th power of that unit.
-/

public section

open Module PiTensorProduct
open scoped TensorProduct

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (E : WeierstrassCurve.Affine F) [E.IsElliptic]

/-- In weight k the coefficient of the invariant differential tensor in a frame multiplied
by a unit u is u to the power −k. -/
theorem repr_invariantDifferential_tensorPower (k : ℕ) (u : E.FunctionFieldˣ) :
    (Basis.piTensorProduct fun _ : Fin k ↦ (invariantDifferentialBasis E).unitsSMul
      (fun _ ↦ u)).repr
      (⨂ₜ[E.FunctionField] _ : Fin k, invariantDifferential E) (fun _ ↦ ()) =
        ((u⁻¹ : E.FunctionFieldˣ) : E.FunctionField) ^ k := by
  classical
  rw [Basis.piTensorProduct_unitsSMul, Basis.repr_unitsSMul, Basis.piTensorProduct_repr_tprod_apply]
  have h : (invariantDifferentialBasis E).repr (invariantDifferential E) () = 1 := by
    rw [← invariantDifferentialBasis_apply E (), Basis.repr_self, Finsupp.single_eq_same]
  simp [h, Units.smul_def]

end WeierstrassCurve.Affine
