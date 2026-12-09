/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import TauCeti.Analysis.CStarAlgebra.Matrix.Opposite

/-!
# Opposites of completely positive maps

A completely positive map gives a completely positive map between the opposite algebras.
At each matrix size the two amplifications correspond under transposition.
-/

public section

open scoped CStarAlgebra
open MulOpposite

namespace CompletelyPositiveMap

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Apply a completely positive map to the underlying elements of the opposite algebras. -/
def op (φ : A →CP B) : Aᵐᵒᵖ →CP Bᵐᵒᵖ where
  __ := (opLinearEquiv ℂ).toLinearMap ∘ₗ φ.toLinearMap ∘ₗ (opLinearEquiv ℂ).symm.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h := φ.map_cstarMatrix_nonneg (M := (CStarMatrix.mopMatrix M).unop)
      (map_nonneg CStarMatrix.mopMatrix hM)
    have heq :
        CStarMatrix.mopMatrix
          (M.map fun x ↦ MulOpposite.op (φ x.unop)) =
          MulOpposite.op ((CStarMatrix.mopMatrix M).unop.map φ) := by
      apply unop_injective
      ext i j
      simp
    have hp : 0 ≤ CStarMatrix.mopMatrix
        (M.map fun x ↦ MulOpposite.op (φ x.unop)) := by
      rw [heq]
      exact h
    -- Expose the entry function of the composed linear map used in the structure field.
    change 0 ≤ M.map (fun x ↦ MulOpposite.op (φ x.unop))
    simpa only [StarAlgEquiv.symm_apply_apply] using
      map_nonneg (CStarMatrix.mopMatrix : _ ≃⋆ₐ[ℂ] _).symm hp

/-- Evaluate the opposite map by applying the original map to the underlying element. -/
@[simp]
theorem op_apply (φ : A →CP B) (a : Aᵐᵒᵖ) : φ.op a = MulOpposite.op (φ a.unop) := (rfl)

end CompletelyPositiveMap
