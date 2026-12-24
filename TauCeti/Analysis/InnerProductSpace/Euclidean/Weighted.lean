/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Real.Sqrt

/-!
# Weighted Euclidean realizations of families

For `𝕜 = ℝ` or `ℂ` (any `RCLike 𝕜`), a family `x : α → 𝕜` with real weights `w : α → ℝ` maps
`𝕜`-linearly into `EuclideanSpace 𝕜 α` via `TauCeti.weightedToLp w x`, multiplying coordinate `a`
by `Real.sqrt (w a)` for an arbitrary coordinate type `α`. When every weight is strictly positive,
this map is injective (`TauCeti.weightedToLp_injective`). When `α` is finite (`[Fintype α]`) and
the weights are nonnegative, the Euclidean inner product and squared norm equal
`∑ a, w a * ⟪x a, y a⟫` and `∑ a, w a * ‖x a‖ ^ 2`.

## Main results

* `TauCeti.weightedToLp`: bundled `𝕜`-linear weighted Euclidean realization
  `(α → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 α` for any type `α`.
* `TauCeti.weightedToLp_injective`: injectivity when every weight is strictly positive (for any
  `α`).
* `TauCeti.weightedToLpEquiv`: the linear equivalence for strictly positive weights.
* `TauCeti.inner_weightedToLp`, `TauCeti.norm_sq_weightedToLp`: inner product and squared norm of
  `TauCeti.weightedToLp` when `[Fintype α]` and weights are nonnegative.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 α : Type*} [RCLike 𝕜]

/-- Weighted Euclidean realization `(α → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 α`, scaling coordinate `a` by
`Real.sqrt (w a)`. -/
noncomputable def weightedToLp (w : α → ℝ) : (α → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 α :=
  (WithLp.linearEquiv 2 𝕜 (α → 𝕜)).symm.toLinearMap.comp
    (LinearMap.piMap fun a ↦ LinearMap.mulLeft 𝕜 ((Real.sqrt (w a) : ℝ) : 𝕜))

/-- Coordinate evaluation of `TauCeti.weightedToLp`. -/
@[simp]
theorem weightedToLp_ofLp (w : α → ℝ) (x : α → 𝕜) (a : α) :
    (weightedToLp w x).ofLp a = (Real.sqrt (w a) : 𝕜) * x a := by
  simp [weightedToLp]

/-- `TauCeti.weightedToLp w` is injective when every weight `w a` is strictly positive. -/
theorem weightedToLp_injective {w : α → ℝ} (hw : ∀ a, 0 < w a) :
    Function.Injective (weightedToLp (𝕜 := 𝕜) w) := by
  rw [weightedToLp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearMap.coe_piMap]
  exact (WithLp.linearEquiv 2 𝕜 (α → 𝕜)).symm.injective.comp
    (Function.Injective.piMap fun a ↦ mul_right_injective₀
      (RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw a))))

/-- Weighted Euclidean realization as a linear equivalence when every weight is positive. -/
noncomputable def weightedToLpEquiv {w : α → ℝ} (hw : ∀ a, 0 < w a) :
    (α → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 α :=
  (LinearEquiv.piCongrRight fun a ↦ LinearEquiv.smulOfUnit
    (Units.map (algebraMap ℝ 𝕜).toMonoidHom (Real.sqrtUnit (hw a)))).trans
      (WithLp.linearEquiv 2 𝕜 _).symm

/-- The positive-weight equivalence has the original weighted realization as its linear map. -/
@[simp]
theorem weightedToLpEquiv_toLinearMap {w : α → ℝ} (hw : ∀ a, 0 < w a) :
    (weightedToLpEquiv (𝕜 := 𝕜) hw).toLinearMap = weightedToLp w := by
  ext x a
  simp [weightedToLpEquiv, weightedToLp, LinearEquiv.smulOfUnit,
    Units.smul_def, Real.val_sqrtUnit]

/-- Coordinates of the positive-weight realization. -/
@[simp]
theorem weightedToLpEquiv_apply {w : α → ℝ} (hw : ∀ a, 0 < w a) (x : α → 𝕜) (a : α) :
    weightedToLpEquiv hw x a = (Real.sqrt (w a) : 𝕜) * x a := by
  rw [← LinearEquiv.coe_toLinearMap, weightedToLpEquiv_toLinearMap]
  -- The function coercion of Euclidean space is `WithLp.ofLp`.
  exact weightedToLp_ofLp w x a

/-- Coordinates of the inverse positive-weight realization. -/
@[simp]
theorem weightedToLpEquiv_symm_apply {w : α → ℝ} (hw : ∀ a, 0 < w a)
    (u : EuclideanSpace 𝕜 α) (a : α) :
    (weightedToLpEquiv hw).symm u a = (Real.sqrt (w a) : 𝕜)⁻¹ * u a := by
  simp [weightedToLpEquiv, LinearEquiv.smulOfUnit, Units.smul_def, Real.val_sqrtUnit]

/-- Inner product of two weighted Euclidean realizations over a finite coordinate type `α` when the
weights `w` are nonnegative. -/
theorem inner_weightedToLp [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (x y : α → 𝕜) :
    ⟪weightedToLp w x, weightedToLp w y⟫_𝕜 = ∑ a : α, (w a : 𝕜) * ⟪x a, y a⟫_𝕜 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsq : ((Real.sqrt (w a) : ℝ) : 𝕜) * (Real.sqrt (w a) : 𝕜) = (w a : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hw a)]
  rw [weightedToLp_ofLp, weightedToLp_ofLp, ← smul_eq_mul _ (x a), ← smul_eq_mul _ (y a),
    inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, hsq]

/-- Squared norm of a weighted Euclidean realization over a finite coordinate type `α` when the
weights `w` are nonnegative. -/
theorem norm_sq_weightedToLp [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (x : α → 𝕜) :
    ‖weightedToLp w x‖ ^ 2 = ∑ a : α, w a * ‖x a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [weightedToLp_ofLp, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hw a)]

end TauCeti
