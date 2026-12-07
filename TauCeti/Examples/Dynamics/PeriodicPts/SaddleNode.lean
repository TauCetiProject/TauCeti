/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.PeriodicPts.SaddleNode

/-!
# The model saddle-node bifurcation on the line

The family `φ_τ (x) = x + x² + 1 - 2τ`, `τ ∈ [0, 1]`, of maps of the line
(`TauCeti.Examples.SaddleNode.saddleNodeHomotopy`) undergoes a saddle-node bifurcation on the
whole line, creating the fixed points `1` and `-1`
(`TauCeti.Examples.SaddleNode.isSaddleNode_saddleNodeHomotopy`). The fixed points of `φ_τ` are the
solutions of `x² = 2τ - 1`: there are none at `τ = 0`, and at `τ = 1` they are `±1`. They all lie
in `[0, 1] × [-1, 1]`, which keeps the fixed set of the family compact.

The derivatives of `φ₁` at `1` and `-1` are `3` and `-1`, so `sign (1 - 3) = -1` and
`sign (1 + 1) = 1` are opposite, as
`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_eq_neg` predicts.
-/

public section

open TopologicalSpace

namespace TauCeti.Examples.SaddleNode

/-- The family `x ↦ x + x² + 1 - 2τ` of maps of the line, a homotopy from `x ↦ x + x² + 1` to
`x ↦ x + x² - 1`. -/
noncomputable def saddleNodeHomotopy :
    (⟨fun x : ℝ ↦ x + x ^ 2 + 1, by fun_prop⟩ : C(ℝ, ℝ)).Homotopy
      ⟨fun x : ℝ ↦ x + x ^ 2 - 1, by fun_prop⟩ where
  toFun y := y.2 + y.2 ^ 2 + 1 - 2 * (y.1 : ℝ)
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by
    simp only [Set.Icc.coe_one, ContinuousMap.coe_mk]
    ring

@[simp]
theorem saddleNodeHomotopy_apply (y : unitInterval × ℝ) :
    saddleNodeHomotopy y = y.2 + y.2 ^ 2 + 1 - 2 * (y.1 : ℝ) := (rfl)

/-- **The model saddle-node bifurcation**: the family `x ↦ x + x² + 1 - 2τ` creates the fixed
points `1` and `-1` on the whole line. -/
theorem isSaddleNode_saddleNodeHomotopy : saddleNodeHomotopy.IsSaddleNode ⊤ 1 (-1) where
  isCompact := by
    -- The fixed points `(τ, x)` are the solutions of `x² = 2τ - 1`, so `|x| ≤ 1`.
    refine ContinuousMap.Homotopy.isCompact_setOf_apply_eq_of_isCompact
      (saddleNodeHomotopy.compContinuousMap (⊤ : Opens ℝ).subtypeVal)
      (F := {y | y.2 ^ 2 = 2 * (y.1 : ℝ) - 1}) ?_ (fun _ _ ↦ trivial) fun t z ↦ ?_
    · refine (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
        (isClosed_eq (by fun_prop) (by fun_prop)) fun y hy ↦ ?_
      rw [Set.mem_ofPred_eq] at hy
      have h₁ := unitInterval.le_one y.1
      exact ⟨trivial, by nlinarith, by nlinarith⟩
    · simp only [ContinuousMap.Homotopy.compContinuousMap_apply, Opens.subtypeVal_apply,
        saddleNodeHomotopy_apply, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
  setOf_left := Set.eq_empty_of_forall_notMem fun z hz ↦ by
    have h : z + z ^ 2 + 1 = z := by simpa only [ContinuousMap.coe_mk] using hz.2
    nlinarith [sq_nonneg z]
  setOf_right := by
    ext z
    simp only [Opens.mem_top, true_and, Set.mem_ofPred_eq, ContinuousMap.coe_mk,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← sub_eq_zero, show z + z ^ 2 - 1 - z = (z - 1) * (z + 1) by ring, mul_eq_zero,
      sub_eq_zero, add_eq_zero_iff_eq_neg]
  ne := by norm_num

end TauCeti.Examples.SaddleNode
