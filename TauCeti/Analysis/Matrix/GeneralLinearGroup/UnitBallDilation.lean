/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Scalar dilations of a transported coordinate unit ball

An invertible matrix over a normed field transports the sup-norm closed unit ball. The sup norm of
its inverse applied to a vector tests membership in each scalar dilation of that ball and gives the
attained minimum of the norms of the scalars whose dilations contain the vector.
-/

public section

open scoped Matrix Pointwise

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [NormedField R]

/-- The inverse image of `v` under `A` has sup norm at most `‖c‖` exactly when `v` belongs to the
`c`-dilation of the coordinate unit ball transported by `A`. -/
theorem norm_inv_mulVec_le_norm_iff_mem_smul (A : GL n R) (v : n → R) (c : R) :
    ‖(A⁻¹).val *ᵥ v‖ ≤ ‖c‖ ↔ v ∈ c • ((fun w ↦ A.val *ᵥ w) '' Metric.closedBall 0 1) := by
  rw [← Set.image_smul_comm _ _ _ (mulVec_smul A.val c),
    Set.mem_image_iff_of_inverse (inv_mulVec_mulVec A) (mulVec_inv_mulVec A),
    smul_unitClosedBall, mem_closedBall_zero_iff]

/-- The sup norm of `A⁻¹` applied to `v` is the least norm of a scalar whose dilation of the
transported coordinate unit ball contains `v`. This includes the case of an empty index type. -/
theorem isLeast_norm_inv_mulVec (A : GL n R) (v : n → R) :
    IsLeast {r : ℝ | ∃ c : R, v ∈ c • ((fun w ↦ A.val *ᵥ w) '' Metric.closedBall 0 1) ∧
      ‖c‖ = r} ‖(A⁻¹).val *ᵥ v‖ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c : R, ‖c‖ = ‖(A⁻¹).val *ᵥ v‖ := by
      set w := (A⁻¹).val *ᵥ v
      rcases isEmpty_or_nonempty n with h | h
      · have hw : w = 0 := funext fun i ↦ isEmptyElim i
        exact ⟨0, by simp only [hw, norm_zero]⟩
      · obtain ⟨i, hi⟩ := (IsGreatest.pi_norm w).1
        exact ⟨w i, hi⟩
    exact ⟨c, (A.norm_inv_mulVec_le_norm_iff_mem_smul v c).mp hc.ge, hc⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (A.norm_inv_mulVec_le_norm_iff_mem_smul v c).mpr hc

end Matrix.GeneralLinearGroup
