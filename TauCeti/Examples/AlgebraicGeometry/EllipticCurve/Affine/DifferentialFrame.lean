/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic

/-!
# Doubling the frame of the invariant differential

The coefficients of the invariant differential and its tensor square in the doubled frame
are one half and one quarter over the function field of an elliptic curve over the rationals.
-/

open Module PiTensorProduct WeierstrassCurve.Affine
open scoped TensorProduct

/-- In the doubled frame the fixed invariant differential and its tensor square have coordinates
one half and one quarter, respectively. -/
example (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    let u := Units.map (algebraMap ℚ E.FunctionField).toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))
    let coord (k : ℕ) :=
      (Basis.piTensorProduct fun _ : Fin k ↦ (invariantDifferentialBasis E).unitsSMul
        (fun _ ↦ u)).repr
        (⨂ₜ[E.FunctionField] _ : Fin k, invariantDifferential E) (fun _ ↦ ())
    coord 1 = 1 / 2 ∧ coord 2 = 1 / 4 := by
  intro u coord
  have h (k : ℕ) : coord k = ((u⁻¹ : E.FunctionFieldˣ) : E.FunctionField) ^ k := by
    dsimp only [coord]
    rw [Basis.piTensorProduct_unitsSMul_const_repr]
    simp [Basis.piTensorProduct_repr_tprod_apply]
  rw [h, h]
  norm_num [u, ← map_inv₀]
