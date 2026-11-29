/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weighted Euclidean realizations of real-valued families

A real-valued family `x : α → ℝ` with weights `w : α → ℝ` maps `ℝ`-linearly into
`EuclideanSpace ℝ α` via `TauCeti.weightedToLp w x`, multiplying coordinate `a` by
`Real.sqrt (w a)` for an arbitrary coordinate type `α`. When every weight is strictly positive,
this map is injective (`TauCeti.weightedToLp_injective`). When `α` is finite (`[Fintype α]`) and
the weights are nonnegative, the Euclidean inner product and squared norm equal
`∑ a, w a * x a * y a` and `∑ a, w a * x a ^ 2`.

## Main results

* `TauCeti.weightedToLp`: bundled `ℝ`-linear weighted Euclidean realization
  `(α → ℝ) →ₗ[ℝ] EuclideanSpace ℝ α` for any type `α`.
* `TauCeti.weightedToLp_injective`: injectivity when every weight is strictly positive (for any
  `α`).
* `TauCeti.inner_weightedToLp`, `TauCeti.norm_sq_weightedToLp`: inner product and squared norm of
  `TauCeti.weightedToLp` when `[Fintype α]` and weights are nonnegative.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- Weighted Euclidean realization `(α → ℝ) →ₗ[ℝ] EuclideanSpace ℝ α`, scaling coordinate `a` by
`Real.sqrt (w a)`. -/
noncomputable def weightedToLp {α : Type*} (w : α → ℝ) : (α → ℝ) →ₗ[ℝ] EuclideanSpace ℝ α :=
  (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap.comp
    (LinearMap.piMap fun a ↦ LinearMap.mulLeft ℝ (Real.sqrt (w a)))

/-- Coordinate evaluation of `TauCeti.weightedToLp`. -/
@[simp]
theorem weightedToLp_ofLp {α : Type*} (w : α → ℝ) (x : α → ℝ) (a : α) :
    (weightedToLp w x).ofLp a = Real.sqrt (w a) * x a := by
  simp [weightedToLp]

/-- `TauCeti.weightedToLp w` is injective when every weight `w a` is strictly positive. -/
theorem weightedToLp_injective {α : Type*} {w : α → ℝ} (hw : ∀ a, 0 < w a) :
    Function.Injective (weightedToLp w) := by
  rw [weightedToLp, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearMap.coe_piMap]
  exact (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.injective.comp
    (Function.Injective.piMap fun a ↦ mul_right_injective₀ (Real.sqrt_ne_zero'.mpr (hw a)))

/-- Inner product of two weighted Euclidean realizations over a finite coordinate type `α` when the
weights `w` are nonnegative. -/
theorem inner_weightedToLp {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (x y : α → ℝ) :
    ⟪weightedToLp w x, weightedToLp w y⟫_ℝ = ∑ a : α, w a * x a * y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [weightedToLp_ofLp, RCLike.inner_apply, conj_trivial]
  linear_combination x a * y a * Real.mul_self_sqrt (hw a)

/-- Squared norm of a weighted Euclidean realization over a finite coordinate type `α` when the
weights `w` are nonnegative. -/
theorem norm_sq_weightedToLp {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (x : α → ℝ) :
    ‖weightedToLp w x‖ ^ 2 = ∑ a : α, w a * x a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedToLp hw]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

end TauCeti
