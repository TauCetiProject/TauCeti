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

The maps `x ↦ x + x² + c` with `c ≥ -1` have no points of least period two: two points `x ≠ y`
exchanged by such a map would have `x + y = -2` and `x² + y² = -2c ≤ 2`, forcing `x = y`. So the
second iterates of the family undergo a saddle-node bifurcation too
(`TauCeti.Examples.SaddleNode.isSaddleNode_comp_saddleNodeHomotopy`). Here the fixed point `-1` of
`φ₁` has derivative `-1`, and it is degenerate as a fixed point of `φ₁²`. The family
`x ↦ x + x² + 1 - 5τ / 4` (`TauCeti.Examples.SaddleNode.quarterSaddleNodeHomotopy`) stops before
that: it creates the fixed points `1 / 2` and `-1 / 2`, with derivatives `2` and `0`, both
nondegenerate fixed points of `φ₁²`, and its second iterates also undergo a saddle-node bifurcation
(`TauCeti.Examples.SaddleNode.isSaddleNode_quarterSaddleNodeHomotopy`,
`TauCeti.Examples.SaddleNode.isSaddleNode_comp_quarterSaddleNodeHomotopy`). The signs
`sign (1 + 2) = sign (1 + 0) = 1` agree, as
`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_add_eq` predicts.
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

/-- A map `x ↦ x + x² + c` with `c ≥ -1` has no points of least period two: if it exchanges `x`
and `y`, then `x = y`. -/
private theorem eq_of_add_sq_add_eq {c x y : ℝ} (hc : -1 ≤ c) (hy : x + x ^ 2 + c = y)
    (hx : y + y ^ 2 + c = x) : y = x := by
  -- `(y - x) (2 + x + y) = 0`, and `x + y = -2` forces `(x - y)² = -4 (1 + c) ≤ 0`.
  have h : (y - x) * (2 + x + y) = 0 := by linear_combination hx - hy
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · have hsq : (x - y) ^ 2 = -4 * (1 + c) := by
      have hxy : y = -2 - x := by linarith
      subst hxy
      linear_combination 4 * hy
    nlinarith [sq_nonneg (x - y)]

/-- **The second iterates of the model family undergo a saddle-node bifurcation**: the maps
`x ↦ x + x² + 1 - 2τ` have no points of least period two. -/
theorem isSaddleNode_comp_saddleNodeHomotopy :
    (saddleNodeHomotopy.comp saddleNodeHomotopy).IsSaddleNode ⊤ 1 (-1) :=
  isSaddleNode_saddleNodeHomotopy.comp_self fun t z _ hz ↦ by
    have ht := unitInterval.le_one t
    simp only [saddleNodeHomotopy_apply] at hz ⊢
    exact eq_of_add_sq_add_eq (c := 1 - 2 * (t : ℝ)) (by linarith) (by ring) (by linarith)

/-- The family `x ↦ x + x² + 1 - 5τ / 4` of maps of the line, a homotopy from `x ↦ x + x² + 1` to
`x ↦ x + x² - 1 / 4`. -/
noncomputable def quarterSaddleNodeHomotopy :
    (⟨fun x : ℝ ↦ x + x ^ 2 + 1, by fun_prop⟩ : C(ℝ, ℝ)).Homotopy
      ⟨fun x : ℝ ↦ x + x ^ 2 - 1 / 4, by fun_prop⟩ where
  toFun y := y.2 + y.2 ^ 2 + 1 - 5 / 4 * (y.1 : ℝ)
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by
    simp only [Set.Icc.coe_one, ContinuousMap.coe_mk]
    ring

@[simp]
theorem quarterSaddleNodeHomotopy_apply (y : unitInterval × ℝ) :
    quarterSaddleNodeHomotopy y = y.2 + y.2 ^ 2 + 1 - 5 / 4 * (y.1 : ℝ) := (rfl)

/-- **A saddle-node bifurcation with nondegenerate second iterates**: the family
`x ↦ x + x² + 1 - 5τ / 4` creates the fixed points `1 / 2` and `-1 / 2` on the whole line. -/
theorem isSaddleNode_quarterSaddleNodeHomotopy :
    quarterSaddleNodeHomotopy.IsSaddleNode ⊤ (1 / 2) (-1 / 2) where
  isCompact := by
    -- The fixed points `(τ, x)` are the solutions of `x² = 5τ / 4 - 1`, so `|x| ≤ 1 / 2`.
    refine ContinuousMap.Homotopy.isCompact_setOf_apply_eq_of_isCompact
      (quarterSaddleNodeHomotopy.compContinuousMap (⊤ : Opens ℝ).subtypeVal)
      (F := {y | y.2 ^ 2 = 5 / 4 * (y.1 : ℝ) - 1}) ?_ (fun _ _ ↦ trivial) fun t z ↦ ?_
    · refine (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
        (isClosed_eq (by fun_prop) (by fun_prop)) fun y hy ↦ ?_
      rw [Set.mem_ofPred_eq] at hy
      have h₁ := unitInterval.le_one y.1
      exact ⟨trivial, by nlinarith, by nlinarith⟩
    · simp only [ContinuousMap.Homotopy.compContinuousMap_apply, Opens.subtypeVal_apply,
        quarterSaddleNodeHomotopy_apply, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
  setOf_left := Set.eq_empty_of_forall_notMem fun z hz ↦ by
    have h : z + z ^ 2 + 1 = z := by simpa only [ContinuousMap.coe_mk] using hz.2
    nlinarith [sq_nonneg z]
  setOf_right := by
    ext z
    simp only [Opens.mem_top, true_and, Set.mem_ofPred_eq, ContinuousMap.coe_mk,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← sub_eq_zero, show z + z ^ 2 - 1 / 4 - z = (z - 1 / 2) * (z - -1 / 2) by ring,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
  ne := by norm_num

/-- **The second iterates of the family `x ↦ x + x² + 1 - 5τ / 4` undergo a saddle-node
bifurcation**, creating the same points `1 / 2` and `-1 / 2`: the maps have no points of least
period two. -/
theorem isSaddleNode_comp_quarterSaddleNodeHomotopy :
    (quarterSaddleNodeHomotopy.comp quarterSaddleNodeHomotopy).IsSaddleNode ⊤ (1 / 2) (-1 / 2) :=
  isSaddleNode_quarterSaddleNodeHomotopy.comp_self fun t z _ hz ↦ by
    have ht := unitInterval.le_one t
    simp only [quarterSaddleNodeHomotopy_apply] at hz ⊢
    exact eq_of_add_sq_add_eq (c := 1 - 5 / 4 * (t : ℝ)) (by linarith) (by ring) (by linarith)

end TauCeti.Examples.SaddleNode
