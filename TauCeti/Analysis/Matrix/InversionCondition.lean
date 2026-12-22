/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.InversionCondition

/-!
# The condition number of matrix inversion

With the spectral norm, the real or complex square matrices form a C⋆-ring and a normed algebra.
So `TauCeti.relativeCondition_ringInverse` gives the relative condition number of inversion at a
square matrix `A`: it is the condition number `TauCeti.conditionNumber A`, that is `κ₂(A)`.

## Main results

* `Matrix.relativeCondition_inv`: the relative condition number of `X ↦ X⁻¹` at a real or
  complex square matrix `A`, in the spectral norm, is `κ₂(A) = ‖A‖ ‖A⁻¹‖`.
-/

public section

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- The relative condition number of inversion at a real or complex square matrix `A`, in the
spectral norm, is `κ₂(A) = ‖A‖ ‖A⁻¹‖`. At a singular matrix both sides are `0`. -/
theorem relativeCondition_inv {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    TauCeti.relativeCondition (fun X : Matrix n n 𝕜 ↦ X⁻¹) A =
      ENNReal.ofReal (TauCeti.conditionNumber A) := by
  have hinv : (fun X : Matrix n n 𝕜 ↦ X⁻¹) = Ring.inverse :=
    funext fun X ↦ X.nonsing_inv_eq_ringInverse
  rw [hinv]
  exact TauCeti.relativeCondition_ringInverse 𝕜 A

end Matrix
