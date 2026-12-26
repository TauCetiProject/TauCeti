/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Norm bounds from an isometric functional calculus

With an isometric continuous functional calculus, the norm of `cfc f a` is the supremum of `|f|`
on the spectrum of `a`, so scalar inequalities on the spectrum become norm inequalities. For a
self-adjoint `a` with nonnegative spectrum, `|x - 1| ≤ |x * x - 1|` for `x ≥ 0` gives
`‖a - 1‖ ≤ ‖a * a - 1‖` (`IsSelfAdjoint.norm_sub_one_le_norm_mul_self_sub_one`).
-/

public section

/-- A self-adjoint element `a` with nonnegative spectrum is at least as close to `1` as its square:
`‖a - 1‖ ≤ ‖a * a - 1‖`, from `|x - 1| ≤ |x * x - 1|` for `x ≥ 0`. -/
theorem IsSelfAdjoint.norm_sub_one_le_norm_mul_self_sub_one {A : Type*} [NormedRing A]
    [StarRing A] [NormedAlgebra ℝ A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    {a : A} (ha : IsSelfAdjoint a) (h : ∀ x ∈ spectrum ℝ a, 0 ≤ x) : ‖a - 1‖ ≤ ‖a * a - 1‖ := by
  have h1 : cfc (fun x : ℝ ↦ x - 1) a = a - 1 := by
    rw [cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ 1) a, cfc_id' ℝ a, cfc_const_one ℝ a]
  have h2 : cfc (fun x : ℝ ↦ x * x - 1) a = a * a - 1 := by
    rw [cfc_sub (fun x : ℝ ↦ x * x) (fun _ ↦ 1) a, cfc_mul (fun x : ℝ ↦ x) (fun x ↦ x) a,
      cfc_id' ℝ a, cfc_const_one ℝ a]
  rw [← h1, ← h2]
  refine norm_cfc_le (norm_nonneg _) fun x hx ↦ ?_
  refine le_trans ?_ (norm_apply_le_norm_cfc (fun x : ℝ ↦ x * x - 1) a hx)
  have hx0 := h x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show x * x - 1 = (x - 1) * (x + 1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
