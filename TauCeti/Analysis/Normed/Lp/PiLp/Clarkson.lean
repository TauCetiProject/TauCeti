/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The two-point sum-and-difference operator on `PiLp`

This file defines the continuous linear operator `(x₀, x₁) ↦ (x₀ + x₁, x₀ - x₁)` on two-point
`PiLp` spaces `PiLp p (fun _ : Fin 2 ↦ X) →L[𝕜] PiLp q (fun _ : Fin 2 ↦ X)` (`PiLp.addSubCLM`)
together with its coordinate evaluation lemma (`PiLp.addSubCLM_apply`) and its endpoint norm
estimates `ℓ¹_2(X) → ℓ^∞_2(X)` (`PiLp.norm_addSubCLM_one_top_apply_le`) and
`ℓ²_2(X) → ℓ²_2(X)` under `InnerProductSpaceable X` (`PiLp.norm_addSubCLM_two_two_apply`).
-/

public noncomputable section

open WithLp
open scoped ENNReal

namespace PiLp

/-- The two-point sum-and-difference operator `(x₀, x₁) ↦ (x₀ + x₁, x₀ - x₁)` from `ℓ^p_2(X)` to
`ℓ^q_2(X)` as a continuous `𝕜`-linear map. -/
def addSubCLM (p q : ℝ≥0∞) (𝕜 X : Type*) [Ring 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [IsTopologicalAddGroup X] [Module 𝕜 X] :
    PiLp p (fun _ : Fin 2 ↦ X) →L[𝕜] PiLp q (fun _ : Fin 2 ↦ X) :=
  let pr := fun i : Fin 2 ↦
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 2 ↦ X) i).comp
      (continuousLinearEquiv p 𝕜 (fun _ : Fin 2 ↦ X)).toContinuousLinearMap
  (continuousLinearEquiv q 𝕜 (fun _ : Fin 2 ↦ X)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then pr 0 + pr 1 else pr 0 - pr 1)

/-- Coordinate evaluation of `PiLp.addSubCLM`. -/
@[simp]
theorem addSubCLM_apply (p q : ℝ≥0∞) (𝕜 : Type*) {X : Type*} [Ring 𝕜]
    [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [Module 𝕜 X]
    (x : PiLp p (fun _ : Fin 2 ↦ X)) (i : Fin 2) :
    addSubCLM p q 𝕜 X x i = if i = 0 then x 0 + x 1 else x 0 - x 1 := by
  split_ifs with hi <;> simp [addSubCLM, hi]

/-- As an operator `ℓ¹_2(X) → ℓ^∞_2(X)`, `PiLp.addSubCLM` has norm at most `1`. -/
theorem norm_addSubCLM_one_top_apply_le (𝕜 : Type*) {X : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] (x : PiLp 1 (fun _ : Fin 2 ↦ X)) :
    ‖addSubCLM 1 ∞ 𝕜 X x‖ ≤ ‖x‖ := by
  have hx : ‖x‖ = ‖x 0‖ + ‖x 1‖ := by
    simp [norm_eq_sum (p := 1) (by simp), Fin.sum_univ_two]
  rw [norm_eq_ciSup, hx]
  refine ciSup_le fun i ↦ ?_
  fin_cases i
  · simpa using norm_add_le (x 0) (x 1)
  · simpa using norm_sub_le (x 0) (x 1)

/-- When `X` satisfies `InnerProductSpaceable`, `PiLp.addSubCLM` from `ℓ²_2(X)` to
`ℓ²_2(X)` scales norms by `√2`. -/
theorem norm_addSubCLM_two_two_apply (𝕜 : Type*) {X : Type*} [Ring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [InnerProductSpaceable X]
    (x : PiLp 2 (fun _ : Fin 2 ↦ X)) :
    ‖addSubCLM 2 2 𝕜 X x‖ = Real.sqrt 2 * ‖x‖ := by
  have hpar : ‖x 0 + x 1‖ ^ (2 : ℝ) + ‖x 0 - x 1‖ ^ (2 : ℝ) =
      2 * (‖x 0‖ ^ (2 : ℝ) + ‖x 1‖ ^ (2 : ℝ)) := by
    simp only [Real.rpow_two, sq]
    exact InnerProductSpaceable.parallelogram_identity (x 0) (x 1)
  rw [norm_eq_sum (p := 2) (by simp), norm_eq_sum (p := 2) (by simp)]
  simp only [ENNReal.toReal_ofNat, Fin.sum_univ_two, addSubCLM_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, hpar, Real.sqrt_eq_rpow]
  exact Real.mul_rpow zero_le_two (by positivity)

end PiLp

end
