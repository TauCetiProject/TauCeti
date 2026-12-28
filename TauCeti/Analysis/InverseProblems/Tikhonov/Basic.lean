/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.SingularSystem
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Tikhonov regularization

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces and a parameter `α`, the
*Tikhonov operator* is `R_α = (α I + K* K)⁻¹ K*`, with the inverse taken as `Ring.inverse`,
which is `0` on a noninvertible operator. For `α > 0` the operator `α I + K* K` is coercive and
hence invertible (`ContinuousLinearMap.IsPositive.isUnit_smul_one_add`), `x_α = R_α y`
is the unique solution of the regularized normal equation `α x + K* K x = K* y`, and it is the
unique minimizer of the Tikhonov functional `‖K x - y‖² + α ‖x‖²`. For `α > 0`, the operator norm
of `R_α` is at most `‖K‖ / α` and at most `1 / (2 √α)`. For `α > 0` the operator `R_α` is continuous
in `α`, and the residual `r = ‖K R_α y - y‖` is at least `‖y‖ - ‖K‖² ‖y‖ / α`; for every `α`,
`α (‖y‖ - r) ≤ ‖K‖² r`. In a singular system
`(σ, e, g)` of `K` and for `α > 0`, the Tikhonov operator filters the coefficients:
`R_α y = ∑ σᵢ / (α + σᵢ²) ⟪gᵢ, y⟫ eᵢ`.

## Main definitions

* `TauCeti.tikhonov`: the Tikhonov operator `R_α`.

## Main statements

* `TauCeti.tikhonov_spec`: the normal equation and the variational characterization of `R_α y`.
* `TauCeti.norm_tikhonov_le`: for `α > 0`, `‖R_α‖ ≤ ‖K‖ / α` and `‖R_α‖ ≤ 1 / (2 √α)`.
* `TauCeti.continuousOn_tikhonov`: `R_α` is continuous in `α > 0`.
* `TauCeti.norm_sub_div_le_norm_tikhonov_sub`: for `α > 0`,
  `‖y‖ - ‖K‖² ‖y‖ / α ≤ ‖K R_α y - y‖`.
* `TauCeti.mul_sub_norm_tikhonov_sub_le`: for every real `α`, `α (‖y‖ - r) ≤ ‖K‖² r` for the
  residual `r`.
* `TauCeti.IsSingularSystem.hasSum_tikhonov`: the Tikhonov filter in a singular system for `α > 0`.
* `TauCeti.tikhonov_apply_eq_smul_of_adjoint_apply_eq`,
  `TauCeti.inner_tikhonov_apply_of_adjoint_apply_eq`: for one singular pair `K e = σ g`,
  `K* g = σ e` and invertible `α I + K* K`, `R_α g = σ / (α + σ²) e` and
  `⟪e, R_α y⟫ = σ / (α + σ²) ⟪g, y⟫`; `TauCeti.eq_zero_of_isUnit_of_add_sq_eq_zero`: such a
  pair has `e = 0` if `α + σ² = 0`.
* `TauCeti.smul_add_adjoint_apply_tikhonov_sub`: the exact-data error `w = R_α K x - x` solves
  `α w + K* K w = -α x` whenever `α I + K* K` is invertible.
* `ContinuousLinearMap.norm_tikhonov_sub_le_norm`: `‖R_α K x - x‖ ≤ ‖x‖` for `α ≥ 0`.
* `ContinuousLinearMap.norm_tikhonov_sub_le_of_adjoint_eq`: `‖R_α K x - x‖ ≤ √α ‖z‖ / 2` for
  `x = K* z` and `α > 0`.
* `ContinuousLinearMap.norm_sub_sq_add_mul_norm_sq_eq`: the Tikhonov functional around a
  solution of the normal equation `α x + K* K x = K* y`.
* `ContinuousLinearMap.mul_norm_le_of_smul_add_adjoint_apply_eq`: a solution of
  `α u + K* K u = v` satisfies `α ‖u‖ ≤ ‖v‖`, for every real `α`.
* `ContinuousLinearMap.bias_le_of_normal_eq`: a solution of `α w + K* K w = u - α x` satisfies
  `α ‖x‖ ≤ ‖u‖ + (α + ‖K‖²) ‖w‖`.
* `ContinuousLinearMap.norm_sub_sq_le_of_smul_add_adjoint_apply_eq`: the solutions `u`, `v` of
  `β u + K* K u = x` and `α v + K* K v = x` for `0 < β < α` satisfy `‖u - v‖² ≤ ‖u‖² - ‖v‖²`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Theorem 15.23, p. 315,
  Theorems 16.4 and 16.5, p. 325.
* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996: (5.2)
  and Theorem 5.1, p. 117.

The variational characterization and the bound `1 / (2 √α)` are adapted, from real to `RCLike`
scalars, from `NASC/Regularization/LinearInverseProblems.lean` (`tikhonov_normal_inner`,
`norm_le_of_tikhonov_normal`, `tikhonov_objective_eq_add_error`,
`exists_tikhonov_normal_solve`) of the project https://github.com/bjbraams/lean-NASC.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

namespace ContinuousLinearMap

variable (K : X →L[𝕜] Y)

/-- The real part of the form of `α I + K* K`: `re ⟪α x + K* K x, w⟫ = α re ⟪x, w⟫ + re ⟪K x, K w⟫`
for real `α`. -/
theorem re_inner_smul_add_adjoint_apply (α : ℝ) (x w : X) :
    RCLike.re ⟪(α : 𝕜) • x + adjoint K (K x), w⟫_𝕜 =
      α * RCLike.re ⟪x, w⟫_𝕜 + RCLike.re ⟪K x, K w⟫_𝕜 := by
  simp [inner_add_left, inner_smul_left, adjoint_inner_left]

/-- **The Tikhonov functional around a solution of the normal equation.** If
`α x + K* K x = K* y`, then for every `v` the functional `‖K v - y‖² + α ‖v‖²` exceeds its value at
`x` by `‖K (v - x)‖² + α ‖v - x‖²`. -/
theorem norm_sub_sq_add_mul_norm_sq_eq {α : ℝ} {x : X} {y : Y}
    (h : (α : 𝕜) • x + adjoint K (K x) = adjoint K y) (v : X) :
    ‖K v - y‖ ^ 2 + α * ‖v‖ ^ 2 =
      (‖K x - y‖ ^ 2 + α * ‖x‖ ^ 2) + (‖K (v - x)‖ ^ 2 + α * ‖v - x‖ ^ 2) := by
  have hcross : RCLike.re ⟪K x - y, K (v - x)⟫_𝕜 + α * RCLike.re ⟪x, v - x⟫_𝕜 = 0 := by
    have := K.re_inner_smul_add_adjoint_apply α x (v - x)
    rw [h, adjoint_inner_left] at this
    rw [inner_sub_left, map_sub]
    linarith
  have hn := norm_add_sq (𝕜 := 𝕜) x (v - x)
  have hKn := norm_add_sq (𝕜 := 𝕜) (K x - y) (K (v - x))
  have hKv : K x - y + K (v - x) = K v - y := by rw [map_sub]; abel
  rw [add_sub_cancel] at hn
  rw [hKv] at hKn
  rw [hn, hKn]
  linear_combination 2 * hcross

/-- Testing the normal equation `α x + K* K x = K* y` against `x` gives
`α ‖x‖² + ‖K x‖² = re ⟪y, K x⟫`. -/
theorem mul_norm_sq_add_norm_sq_eq_re_inner {α : ℝ} {x : X} {y : Y}
    (h : (α : 𝕜) • x + adjoint K (K x) = adjoint K y) :
    α * ‖x‖ ^ 2 + ‖K x‖ ^ 2 = RCLike.re ⟪y, K x⟫_𝕜 := by
  have := K.re_inner_smul_add_adjoint_apply α x x
  rwa [h, adjoint_inner_left, inner_self_eq_norm_sq, inner_self_eq_norm_sq, eq_comm] at this

/-- A solution of `α u + K* K u = v` satisfies `α ‖u‖ ≤ ‖v‖`, for every real `α`. -/
theorem mul_norm_le_of_smul_add_adjoint_apply_eq {α : ℝ} {u v : X}
    (h : (α : 𝕜) • u + adjoint K (K u) = v) : α * ‖u‖ ≤ ‖v‖ := by
  have key := K.re_inner_smul_add_adjoint_apply α u u
  rw [h, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at key
  have hle : RCLike.re ⟪v, u⟫_𝕜 ≤ ‖v‖ * ‖u‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg v
  · have h1 : α * ‖u‖ * ‖u‖ ≤ ‖v‖ * ‖u‖ := by nlinarith [sq_nonneg ‖K u‖]
    exact le_of_mul_le_mul_right h1 h0

/-- For real `α`, a solution of `α w + K* K w = u - α x` satisfies
`α ‖x‖ ≤ ‖u‖ + (α + ‖K‖²) ‖w‖`. Taking `u = 0` gives the exact-data bias bound. -/
theorem bias_le_of_normal_eq {u x w : X} {α : ℝ}
    (hw : (α : 𝕜) • w + adjoint K (K w) = u - (α : 𝕜) • x) :
    α * ‖x‖ ≤ ‖u‖ + (α + ‖K‖ ^ 2) * ‖w‖ := by
  have h₁ : ‖adjoint K (K w)‖ ≤ ‖K‖ ^ 2 * ‖w‖ :=
    ((adjoint K ∘L K).le_opNorm w).trans_eq (by rw [norm_adjoint_comp_self, sq])
  have hu : (α : 𝕜) • (x + w) = u - adjoint K (K w) := by
    rw [smul_add, eq_sub_iff_add_eq, add_assoc, hw, add_sub_cancel]
  have h₂ := norm_sub_le u (adjoint K (K w))
  rw [← hu, norm_smul, RCLike.norm_ofReal] at h₂
  have h₃ := abs_norm_sub_norm_le x (-w)
  rw [norm_neg, sub_neg_eq_add] at h₃
  have h₄ : α * (‖x‖ - ‖w‖) ≤ |α| * ‖x + w‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
  linarith

/-- The solutions of `β u + K* K u = x` and `α v + K* K v = x` for `0 < β < α` satisfy
`‖u - v‖² ≤ ‖u‖² - ‖v‖²`. -/
theorem norm_sub_sq_le_of_smul_add_adjoint_apply_eq {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {u v x : X} (hu : (β : 𝕜) • u + adjoint K (K u) = x)
    (hv : (α : 𝕜) • v + adjoint K (K v) = x) : ‖u - v‖ ^ 2 ≤ ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  have hTd : adjoint K (K (u - v)) = (α : 𝕜) • v - (β : 𝕜) • u := by
    rw [map_sub, map_sub, eq_sub_of_add_eq' hu, eq_sub_of_add_eq' hv]
    abel
  have hpos : 0 ≤ RCLike.re ⟪adjoint K (K (u - v)), u - v⟫_𝕜 := by
    rw [adjoint_inner_left]
    exact inner_self_nonneg
  rw [hTd] at hpos
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, RCLike.conj_ofReal, map_sub,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at hpos
  rw [inner_re_symm (𝕜 := 𝕜) v u] at hpos
  have hD := norm_sub_sq (𝕜 := 𝕜) u v
  have hD0 := sq_nonneg ‖u - v‖
  set r := RCLike.re ⟪u, v⟫_𝕜
  have h2r : 2 * r ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith
  have hUV : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2r (by linarith : (0 : ℝ) ≤ α + β)]
  nlinarith [mul_le_mul_of_nonneg_left hUV hβ.le]

end ContinuousLinearMap

namespace TauCeti

/-- The **Tikhonov operator** `R_α = (α I + K* K)⁻¹ K*`. The inverse is `Ring.inverse`, which is
`0` on a noninvertible operator; for `α > 0` the operator `α I + K* K` is invertible. -/
noncomputable def tikhonov (K : X →L[𝕜] Y) (α : ℝ) : Y →L[𝕜] X :=
  Ring.inverse ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K) ∘L adjoint K

variable (K : X →L[𝕜] Y)

/-- The defining formula of `TauCeti.tikhonov`. -/
theorem tikhonov_def (α : ℝ) :
    tikhonov K α = Ring.inverse ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K) ∘L adjoint K :=
  (rfl)

/-- The Tikhonov operator of the zero operator is `0`. -/
@[simp]
theorem tikhonov_zero_left (α : ℝ) : tikhonov (0 : X →L[𝕜] Y) α = 0 := by
  simp [tikhonov_def]

/-- **The regularized normal equation**: when `α I + K* K` is invertible, `x_α = R_α y`
satisfies `α x_α + K* K x_α = K* y`. -/
theorem smul_tikhonov_add_adjoint_apply {α : ℝ}
    (hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)) (y : Y) :
    (α : 𝕜) • tikhonov K α y + adjoint K (K (tikhonov K α y)) = adjoint K y := by
  have h := congrArg (· (adjoint K y))
    (Ring.mul_inverse_cancel _ hA)
  simpa only [tikhonov_def, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self,
    comp_apply] using h

/-- When `α I + K* K` is invertible, every solution of the regularized normal equation
`α x + K* K x = K* y` is `R_α y`. -/
theorem eq_tikhonov_of_smul_add_adjoint_apply_eq {α : ℝ}
    (hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)) {x : X} {y : Y}
    (h : (α : 𝕜) • x + adjoint K (K x) = adjoint K y) : x = tikhonov K α y := by
  have h' := congrArg (· x)
    (Ring.inverse_mul_cancel _ hA)
  simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, comp_apply, h] at h'
  rw [tikhonov_def, comp_apply, h']

/-- The Tikhonov solution is orthogonal to the kernel of `K`, for every real `α` (when
`α I + K* K` is not invertible, `R_α = 0`). -/
theorem tikhonov_apply_mem_orthogonal_ker (α : ℝ) (y : Y) :
    tikhonov K α y ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  by_cases hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)
  swap
  · simp [tikhonov_def, Ring.inverse_non_unit _ hA]
  have hx := smul_tikhonov_add_adjoint_apply K hA y
  rw [Submodule.mem_orthogonal]
  intro z hz
  have hKz : K z = 0 := by simpa using LinearMap.mem_ker.1 hz
  -- Testing the normal equation against `z ∈ ker K` gives `α ⟪z, R_α y⟫ = 0`.
  have hin := congrArg (⟪z, ·⟫_𝕜) hx
  simp only [inner_add_right, inner_smul_right, adjoint_inner_right, hKz, inner_zero_left,
    add_zero, mul_eq_zero] at hin
  rcases hin with h0 | h0
  · -- For `α = 0`, invertibility of `K* K` forces `z = 0`.
    have hz0 : z = 0 := by
      have hz' : (α : 𝕜) • z + adjoint K (K z) = adjoint K (0 : Y) := by
        simp [h0, hKz]
      simpa only [map_zero] using eq_tikhonov_of_smul_add_adjoint_apply_eq K hA hz'
    simp [hz0]
  · exact h0

/-- **The variational characterization of Tikhonov regularization.** For `α > 0`, the operator
`α I + K* K` is invertible, `R_α y` solves the regularized normal equation `α x + K* K x = K* y`
and is its only solution, and `R_α y` is the unique minimizer of the Tikhonov functional
`‖K x - y‖² + α ‖x‖²`. -/
theorem tikhonov_spec {α : ℝ} (hα : 0 < α) (y : Y) :
    IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K) ∧
    (α : 𝕜) • tikhonov K α y + adjoint K (K (tikhonov K α y)) = adjoint K y ∧
    (∀ x, (α : 𝕜) • x + adjoint K (K x) = adjoint K y → x = tikhonov K α y) ∧
    ∀ x, x ≠ tikhonov K α y →
      ‖K (tikhonov K α y) - y‖ ^ 2 + α * ‖tikhonov K α y‖ ^ 2 < ‖K x - y‖ ^ 2 + α * ‖x‖ ^ 2 := by
  have hA := K.isPositive_adjoint_comp_self.isUnit_smul_one_add hα
  refine ⟨hA, smul_tikhonov_add_adjoint_apply K hA y,
    fun x hx ↦ eq_tikhonov_of_smul_add_adjoint_apply_eq K hA hx, fun x hx ↦ ?_⟩
  rw [K.norm_sub_sq_add_mul_norm_sq_eq (smul_tikhonov_add_adjoint_apply K hA y) x]
  have : 0 < ‖x - tikhonov K α y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have : 0 < α * ‖x - tikhonov K α y‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖K (x - tikhonov K α y)‖]

/-- **Norm bounds for the Tikhonov operator.** For `α > 0`, `‖R_α‖ ≤ ‖K‖ / α` and
`‖R_α‖ ≤ 1 / (2 √α)`; the second bound does not depend on `K`. -/
theorem norm_tikhonov_le {α : ℝ} (hα : 0 < α) :
    ‖tikhonov K α‖ ≤ ‖K‖ / α ∧ ‖tikhonov K α‖ ≤ 1 / (2 * Real.sqrt α) := by
  have hA := K.isPositive_adjoint_comp_self.isUnit_smul_one_add hα
  -- Both bounds come from `α ‖x‖² + ‖K x‖² = re ⟪y, K x⟫ ≤ ‖y‖ ‖K x‖` for `x = R_α y`.
  have key (y : Y) : α * ‖tikhonov K α y‖ ^ 2 + ‖K (tikhonov K α y)‖ ^ 2 ≤
      ‖y‖ * ‖K (tikhonov K α y)‖ :=
    (K.mul_norm_sq_add_norm_sq_eq_re_inner (smul_tikhonov_add_adjoint_apply K hA y)).le.trans
      ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
  constructor
  · refine opNorm_le_bound _ (div_nonneg (norm_nonneg K) hα.le) fun y ↦ ?_
    have hKx := mul_le_mul_of_nonneg_left (K.le_opNorm (tikhonov K α y)) (norm_nonneg y)
    have h1 : ‖tikhonov K α y‖ * α * ‖tikhonov K α y‖ ≤ ‖K‖ * ‖y‖ * ‖tikhonov K α y‖ := by
      nlinarith [key y, sq_nonneg ‖K (tikhonov K α y)‖]
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    rcases (norm_nonneg (tikhonov K α y)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      positivity
    · exact le_of_mul_le_mul_right h1 h0
  · refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have hsq : 4 * α * ‖tikhonov K α y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      nlinarith [key y, sq_nonneg (‖K (tikhonov K α y)‖ - ‖y‖ / 2)]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg y) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]
    linarith

/-- The Tikhonov operator `R_α` depends continuously on the parameter `α > 0`. -/
theorem continuousOn_tikhonov : ContinuousOn (tikhonov K) (Set.Ioi 0) := by
  intro α hα
  have hA := K.isPositive_adjoint_comp_self.isUnit_smul_one_add (Set.mem_Ioi.1 hα)
  have hcont : Continuous fun β : ℝ ↦ (β : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K := by fun_prop
  -- `Ring.inverse` is continuous at the unit `α I + K* K`.
  have hinv := ContinuousAt.comp_of_eq (NormedRing.inverse_continuousAt hA.unit)
    hcont.continuousAt hA.unit_spec.symm
  rw [funext (tikhonov_def K)]
  exact (hinv.clm_comp continuousAt_const).continuousWithinAt

/-- For `α > 0`, the residual of the Tikhonov solution satisfies
`‖y‖ - ‖K‖² ‖y‖ / α ≤ ‖K R_α y - y‖`. -/
theorem norm_sub_div_le_norm_tikhonov_sub {α : ℝ} (hα : 0 < α) (y : Y) :
    ‖y‖ - ‖K‖ ^ 2 * ‖y‖ / α ≤ ‖K (tikhonov K α y) - y‖ := by
  have hR := (norm_tikhonov_le K hα).1
  have h1 : ‖K (tikhonov K α y)‖ ≤ ‖K‖ * (‖K‖ / α * ‖y‖) :=
    (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))) (norm_nonneg _))
  have h2 := norm_sub_norm_le y (K (tikhonov K α y))
  rw [norm_sub_rev] at h2
  calc ‖y‖ - ‖K‖ ^ 2 * ‖y‖ / α = ‖y‖ - ‖K‖ * (‖K‖ / α * ‖y‖) := by ring
    _ ≤ _ := by linarith

/-- The residual `r = ‖K R_α y - y‖` of the Tikhonov solution bounds the parameter:
`α (‖y‖ - r) ≤ ‖K‖² r`, for every real `α`. -/
theorem mul_sub_norm_tikhonov_sub_le (α : ℝ) (y : Y) :
    α * (‖y‖ - ‖K (tikhonov K α y) - y‖) ≤ ‖K‖ ^ 2 * ‖K (tikhonov K α y) - y‖ := by
  by_cases hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)
  swap
  · have h0 : tikhonov K α y = 0 := by simp [tikhonov_def, Ring.inverse_non_unit _ hA]
    rw [h0, map_zero, zero_sub, norm_neg, sub_self, mul_zero]
    positivity
  set v := tikhonov K α y
  -- The normal equation in the form `α R_α y = K* (y - K R_α y)`.
  have hnormal : (α : 𝕜) • v = adjoint K (y - K v) := by
    rw [map_sub, ← smul_tikhonov_add_adjoint_apply K hA y, add_sub_cancel_right]
  have hop := (adjoint K).le_opNorm (y - K v)
  rw [← hnormal, norm_smul, RCLike.norm_ofReal, LinearIsometryEquiv.norm_map,
    norm_sub_rev] at hop
  have hlow : |‖y‖ - ‖K v - y‖| ≤ ‖K‖ * ‖v‖ := by
    have := abs_norm_sub_norm_le y (y - K v)
    rw [sub_sub_cancel, norm_sub_rev y] at this
    exact this.trans (K.le_opNorm v)
  calc α * (‖y‖ - ‖K v - y‖) ≤ |α| * |‖y‖ - ‖K v - y‖| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ |α| * (‖K‖ * ‖v‖) := mul_le_mul_of_nonneg_left hlow (abs_nonneg α)
    _ = ‖K‖ * (|α| * ‖v‖) := by ring
    _ ≤ ‖K‖ * (‖K‖ * ‖K v - y‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
    _ = ‖K‖ ^ 2 * ‖K v - y‖ := by ring

/-- The exact-data error `w = R_α K x - x` of Tikhonov regularization solves
`α w + K* K w = -α x`, whenever `α I + K* K` is invertible. -/
theorem smul_add_adjoint_apply_tikhonov_sub {α : ℝ}
    (hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)) (x : X) :
    (α : 𝕜) • (tikhonov K α (K x) - x) + adjoint K (K (tikhonov K α (K x) - x)) =
      -((α : 𝕜) • x) := by
  rw [smul_sub, map_sub, map_sub, ← smul_tikhonov_add_adjoint_apply K hA (K x)]
  abel

/-- A singular pair `K e = σ g`, `K* g = σ e` with `α + σ² = 0` has `e = 0` when `α I + K* K` is
invertible: `e` lies in the kernel of `α I + K* K`, since `K* K e = σ² e`. -/
theorem eq_zero_of_isUnit_of_add_sq_eq_zero {α σ : ℝ}
    (hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)) (hασ : α + σ ^ 2 = 0) {e : X}
    {g : Y} (he : K e = (σ : 𝕜) • g) (hg : adjoint K g = (σ : 𝕜) • e) : e = 0 := by
  refine (eq_tikhonov_of_smul_add_adjoint_apply_eq K hA ?_).trans (map_zero _)
  rw [he, map_smul, hg, smul_smul, ← add_smul, map_zero, ← RCLike.ofReal_mul, ← sq,
    ← RCLike.ofReal_add, hασ, RCLike.ofReal_zero, zero_smul]

/-- **Tikhonov regularization of a singular vector.** If `K e = σ g` and `K* g = σ e`, then
`R_α g = σ / (α + σ²) e` whenever `α I + K* K` is invertible. (If `α + σ² = 0`, then `e = 0`
and both sides vanish.) -/
theorem tikhonov_apply_eq_smul_of_adjoint_apply_eq {α σ : ℝ}
    (hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)) {e : X} {g : Y}
    (he : K e = (σ : 𝕜) • g) (hg : adjoint K g = (σ : 𝕜) • e) :
    tikhonov K α g = ((σ / (α + σ ^ 2) : ℝ) : 𝕜) • e := by
  by_cases hασ : α + σ ^ 2 = 0
  · have h0 := eq_zero_of_isUnit_of_add_sq_eq_zero K hA hασ he hg
    rw [h0, smul_zero] at hg
    rw [h0, smul_zero, tikhonov_def, comp_apply, hg, map_zero]
  refine (eq_tikhonov_of_smul_add_adjoint_apply_eq K hA ?_).symm
  rw [map_smul, map_smul, he, map_smul, hg, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  have hασ' : ((α : 𝕜) + (σ : 𝕜) ^ 2) ≠ 0 := by exact_mod_cast hασ
  push_cast
  field_simp

/-- **The Tikhonov filter on one singular pair.** If `K e = σ g` and `K* g = σ e`, then
`⟪e, R_α y⟫ = σ / (α + σ²) ⟪g, y⟫` whenever `α I + K* K` is invertible. (If `α + σ² = 0`, then
`e = 0` and both sides vanish.) -/
theorem inner_tikhonov_apply_of_adjoint_apply_eq {α σ : ℝ}
    (hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)) {e : X} {g : Y}
    (he : K e = (σ : 𝕜) • g) (hg : adjoint K g = (σ : 𝕜) • e) (y : Y) :
    ⟪e, tikhonov K α y⟫_𝕜 = ((σ / (α + σ ^ 2) : ℝ) : 𝕜) * ⟪g, y⟫_𝕜 := by
  by_cases hασ : α + σ ^ 2 = 0
  · rw [eq_zero_of_isUnit_of_add_sq_eq_zero K hA hασ he hg, hασ, div_zero, RCLike.ofReal_zero,
      zero_mul, inner_zero_left]
  -- Test the normal equation against `e`, using `K* K e = σ² e`.
  have hi := congrArg (⟪e, ·⟫_𝕜) (smul_tikhonov_add_adjoint_apply K hA y)
  rw [inner_add_right, inner_smul_right, adjoint_inner_right, adjoint_inner_right, he,
    inner_smul_left, inner_smul_left, ← adjoint_inner_left K, hg, inner_smul_left,
    RCLike.conj_ofReal] at hi
  have hασ' : ((α : 𝕜) + (σ : 𝕜) ^ 2) ≠ 0 := by exact_mod_cast hασ
  push_cast
  field_simp
  linear_combination hi

/-- **The Tikhonov filter.** In a singular system `(σ, e, g)` of `K` and for `α > 0`,
`R_α y = ∑ σᵢ / (α + σᵢ²) ⟪gᵢ, y⟫ eᵢ`. -/
theorem IsSingularSystem.hasSum_tikhonov {ι : Type*} {K : X →L[𝕜] Y} {σ : ι → ℝ} {e : ι → X}
    {g : ι → Y} (h : IsSingularSystem K σ e g) {α : ℝ} (hα : 0 < α) (y : Y) :
    HasSum (fun i ↦ (((σ i / (α + σ i ^ 2) : ℝ) : 𝕜) * ⟪g i, y⟫_𝕜) • e i) (tikhonov K α y) := by
  refine (h.hasSum_inner_smul (tikhonov_apply_mem_orthogonal_ker K α y)).congr_fun fun i ↦ ?_
  rw [inner_tikhonov_apply_of_adjoint_apply_eq K
    (K.isPositive_adjoint_comp_self.isUnit_smul_one_add hα) (h.apply_e i) (h.adjoint_apply_g i)]

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable (K : X →L[𝕜] Y)

/-- The exact-data error of Tikhonov regularization is at most the datum: `‖R_α K x - x‖ ≤ ‖x‖`
for `α ≥ 0`. -/
theorem norm_tikhonov_sub_le_norm {α : ℝ} (hα : 0 ≤ α) (x : X) :
    ‖tikhonov K α (K x) - x‖ ≤ ‖x‖ := by
  by_cases hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)
  swap
  · -- `R_α = 0` when `α I + K* K` is not invertible.
    simp [tikhonov_def, Ring.inverse_non_unit _ hA]
  rcases hα.eq_or_lt with rfl | hα
  · -- For `α = 0` and `K* K` invertible, `R_0 K x = x`.
    rw [← eq_tikhonov_of_smul_add_adjoint_apply_eq K hA (x := x) (by simp), sub_self, norm_zero]
    exact norm_nonneg x
  have h := K.mul_norm_le_of_smul_add_adjoint_apply_eq (smul_add_adjoint_apply_tikhonov_sub K hA x)
  rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos hα] at h
  exact le_of_mul_le_mul_left h hα

/-- **The rate `O(√α)` in the range of `K*`.** For `x = K* z` and `α > 0`,
`‖R_α K x - x‖ ≤ √α ‖z‖ / 2`. -/
theorem norm_tikhonov_sub_le_of_adjoint_eq {α : ℝ} (hα : 0 < α) {x : X} {z : Y}
    (hx : adjoint K z = x) : ‖tikhonov K α (K x) - x‖ ≤ √α * ‖z‖ / 2 := by
  have hA := (tikhonov_spec K hα z).1
  -- The error solves the normal equation with datum `-α z`, so it is `-α R_α z`.
  have he : tikhonov K α (K x) - x = tikhonov K α (-((α : 𝕜) • z)) :=
    eq_tikhonov_of_smul_add_adjoint_apply_eq K hA (by
      rw [smul_add_adjoint_apply_tikhonov_sub K hA, map_neg, map_smul, hx])
  calc ‖tikhonov K α (K x) - x‖ ≤ 1 / (2 * √α) * (α * ‖z‖) := by
        rw [he]
        refine ((tikhonov K α).le_of_opNorm_le (norm_tikhonov_le K hα).2 _).trans_eq ?_
        rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
    _ = √α * ‖z‖ / 2 := by
        field_simp
        rw [Real.sq_sqrt hα.le]

end ContinuousLinearMap
