/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Landweber iteration

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces and a step size `a`, the
*Landweber operators* are `R_m = a ∑_{k=0}^{m} (I - a K* K)^k K*`, and the *Landweber iterates*
for data `y` are `x₀ = a K* y`, `x_k = (I - a K* K) x_{k-1} + a K* y`, the gradient steps for
`‖K x - y‖² / 2` started from `0`. The index `m` counts `m + 1` gradient steps, and `x_m = R_m y`.

For `0 ≤ a` and `a ‖K‖² ≤ 1` the noise amplification is at most `‖R_m‖ ≤ √(a (m + 1))`. The
proof is elementary: one step `T = I - a K* K` satisfies `‖T x‖² + a ‖K x‖² ≤ ‖x‖²`, so the
squared image norms satisfy `a ∑_{j ≤ m} ‖K T^j x‖² ≤ ‖x‖²`, and the Cauchy–Schwarz inequality
bounds the adjoint `R_m* x = a ∑_{j ≤ m} K T^j x`.

## Main definitions

* `TauCeti.landweberStep K a`: one Landweber step `T = I - a K* K`.
* `TauCeti.landweberFilter K a m`: the Landweber operator `R_m`.
* `TauCeti.landweberIterate K a y m`: the Landweber iterate `x_m`.

## Main results

* `TauCeti.landweberFilter_succ`: the recursion `R_{m+1} = (I - a K* K) R_m + a K*`.
* `TauCeti.landweberIterate_eq`: `x_m = R_m y`.
* `TauCeti.adjoint_landweberStep`, `TauCeti.adjoint_landweberFilter_apply`: `T* = T` and
  `R_m* x = a ∑_{j ≤ m} K T^j x`.
* `TauCeti.norm_landweberStep_apply_sq_add_le`,
  `TauCeti.norm_landweberStep_pow_apply_sq_add_sum_le`: the energy descent of the steps.
* `TauCeti.norm_landweberFilter_le`: `‖R_m‖ ≤ √(a (m + 1))` for `0 ≤ a` and `a ‖K‖² ≤ 1`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 15.27 and (15.45),
  p. 319.
* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  Lemma 6.2, p. 156.
* The noise bound is adapted from `landweberFilter`, `landweber_step_norm_sq_le`,
  `landweber_step_sum_norm_sq_le` and `norm_landweberFilter_le` in
  `NASC/Regularization/LinearInverseProblems.lean` of https://github.com/bjbraams/lean-NASC,
  stated there over `ℝ`.
-/

public section

open ContinuousLinearMap (adjoint)
open RCLike

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- One **Landweber step** `T = I - a K* K` with step size `a`, the linear part of a gradient step
for `‖K x - y‖² / 2`. -/
noncomputable def landweberStep (K : X →L[𝕜] Y) (a : ℝ) : X →L[𝕜] X :=
  1 - (a : 𝕜) • (adjoint K ∘L K)

/-- The **Landweber operator** `R_m = a ∑_{k=0}^{m} (I - a K* K)^k K*` with step size `a`; the
index `m` counts `m + 1` gradient steps. -/
noncomputable def landweberFilter (K : X →L[𝕜] Y) (a : ℝ) (m : ℕ) : Y →L[𝕜] X :=
  (a : 𝕜) • ∑ k ∈ Finset.range (m + 1), (landweberStep K a ^ k) ∘L adjoint K

/-- The **Landweber iterates** `x₀ = a K* y`, `x_k = (I - a K* K) x_{k-1} + a K* y` with step
size `a` and data `y`. -/
noncomputable def landweberIterate (K : X →L[𝕜] Y) (a : ℝ) (y : Y) : ℕ → X
  | 0 => (a : 𝕜) • adjoint K y
  | k + 1 => landweberStep K a (landweberIterate K a y k) + (a : 𝕜) • adjoint K y

variable (K : X →L[𝕜] Y)

/-- The defining formula of the Landweber step, `T = I - a K* K`. -/
theorem landweberStep_def (a : ℝ) : landweberStep K a = 1 - (a : 𝕜) • (adjoint K ∘L K) :=
  (rfl)

/-- The Landweber step applied to a vector: `T x = x - a K* K x`. -/
theorem landweberStep_apply (a : ℝ) (x : X) :
    landweberStep K a x = x - (a : 𝕜) • adjoint K (K x) :=
  (rfl)

/-- The Landweber step is self-adjoint: `T* = T`. -/
@[simp]
theorem adjoint_landweberStep (a : ℝ) : adjoint (landweberStep K a) = landweberStep K a := by
  simp [landweberStep_def, map_smulₛₗ, ContinuousLinearMap.adjoint_comp]

/-- The powers of the Landweber step are self-adjoint: `(T^k)* = T^k`. -/
@[simp]
theorem adjoint_landweberStep_pow (a : ℝ) (k : ℕ) :
    adjoint (landweberStep K a ^ k) = landweberStep K a ^ k := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
    adjoint_landweberStep]

/-- The defining formula of the Landweber operator. -/
theorem landweberFilter_def (a : ℝ) (m : ℕ) :
    landweberFilter K a m =
      (a : 𝕜) • ∑ k ∈ Finset.range (m + 1), (landweberStep K a ^ k) ∘L adjoint K :=
  (rfl)

/-- The first Landweber operator is `R_0 = a K*`. -/
@[simp]
theorem landweberFilter_zero (a : ℝ) : landweberFilter K a 0 = (a : 𝕜) • adjoint K := by
  ext y
  simp [landweberFilter_def]

/-- The Landweber operators satisfy the recursion `R_{m+1} = (I - a K* K) R_m + a K*`. -/
theorem landweberFilter_succ (a : ℝ) (m : ℕ) :
    landweberFilter K a (m + 1) =
      landweberStep K a ∘L landweberFilter K a m + (a : 𝕜) • adjoint K := by
  ext y
  simp only [landweberFilter_def, Finset.sum_range_succ' _ (m + 1), pow_succ', pow_zero,
    add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
    one_apply_eq_self, map_smul, map_sum, smul_add]

/-- The adjoint of the Landweber operator: `R_m* x = a ∑_{j ≤ m} K T^j x` with
`T = I - a K* K`. -/
theorem adjoint_landweberFilter_apply (a : ℝ) (m : ℕ) (x : X) :
    adjoint (landweberFilter K a m) x =
      (a : 𝕜) • ∑ j ∈ Finset.range (m + 1), K ((landweberStep K a ^ j) x) := by
  simp [landweberFilter_def, map_smulₛₗ, map_sum, ContinuousLinearMap.adjoint_comp]

/-- The first Landweber iterate is `x₀ = a K* y`. -/
@[simp]
theorem landweberIterate_zero (a : ℝ) (y : Y) :
    landweberIterate K a y 0 = (a : 𝕜) • adjoint K y :=
  (rfl)

/-- The Landweber iterates satisfy `x_{k+1} = (I - a K* K) x_k + a K* y`. -/
theorem landweberIterate_succ (a : ℝ) (y : Y) (k : ℕ) :
    landweberIterate K a y (k + 1) =
      landweberStep K a (landweberIterate K a y k) + (a : 𝕜) • adjoint K y :=
  (rfl)

/-- The Landweber iterates are the Landweber operators applied to the data: `x_m = R_m y`. -/
theorem landweberIterate_eq (a : ℝ) (y : Y) (m : ℕ) :
    landweberIterate K a y m = landweberFilter K a m y := by
  induction m with
  | zero => simp
  | succ m ih => simp [landweberIterate_succ, ih, landweberFilter_succ]

/-- **Energy descent of one Landweber step.** For `0 ≤ a` and `a ‖K‖² ≤ 1`, the step
`T = I - a K* K` satisfies `‖T x‖² + a ‖K x‖² ≤ ‖x‖²`. -/
theorem norm_landweberStep_apply_sq_add_le {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 1)
    (x : X) :
    ‖landweberStep K a x‖ ^ 2 + a * ‖K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hre : re (inner 𝕜 x (adjoint K (K x))) = ‖K x‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  have hop : ‖adjoint K (K x)‖ ≤ ‖K‖ * ‖K x‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using (adjoint K).le_opNorm (K x)
  have hsq : a ^ 2 * ‖adjoint K (K x)‖ ^ 2 ≤ a * ‖K x‖ ^ 2 := by
    calc a ^ 2 * ‖adjoint K (K x)‖ ^ 2 ≤ a ^ 2 * (‖K‖ * ‖K x‖) ^ 2 := by gcongr
      _ = (a * ‖K‖ ^ 2) * (a * ‖K x‖ ^ 2) := by ring
      _ ≤ a * ‖K x‖ ^ 2 := mul_le_of_le_one_left (by positivity) haK
  rw [landweberStep_apply, @norm_sub_sq 𝕜]
  simp only [inner_smul_right, re_ofReal_mul, hre, norm_smul, norm_ofReal, abs_of_nonneg ha,
    mul_pow]
  linarith

/-- **Accumulated energy of the Landweber steps.** For `0 ≤ a` and `a ‖K‖² ≤ 1`, the step
`T = I - a K* K` satisfies `‖T^m x‖² + a ∑_{j < m} ‖K T^j x‖² ≤ ‖x‖²`. -/
theorem norm_landweberStep_pow_apply_sq_add_sum_le {a : ℝ} (ha : 0 ≤ a)
    (haK : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) (x : X) :
    ‖(landweberStep K a ^ m) x‖ ^ 2 +
        a * ∑ j ∈ Finset.range m, ‖K ((landweberStep K a ^ j) x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ' (landweberStep K a) m, mul_apply_eq_comp, mul_add]
    have h := norm_landweberStep_apply_sq_add_le K ha haK ((landweberStep K a ^ m) x)
    linarith

/-- **Noise amplification of the Landweber iteration.** For `0 ≤ a` and `a ‖K‖² ≤ 1`, the
Landweber operators satisfy `‖R_m‖ ≤ √(a (m + 1))`. -/
theorem norm_landweberFilter_le {a : ℝ} (ha : 0 ≤ a) (haK : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) :
    ‖landweberFilter K a m‖ ≤ Real.sqrt (a * (m + 1)) := by
  rw [← LinearIsometryEquiv.norm_map adjoint (landweberFilter K a m)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  rw [adjoint_landweberFilter_apply, norm_smul, norm_ofReal, abs_of_nonneg ha]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  set Q : ℕ → ℝ := fun j ↦ ‖K ((landweberStep K a ^ j) x)‖
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1)) (f := Q)
  rw [Finset.card_range, Nat.cast_succ] at hCS
  have henergy : a * ∑ j ∈ Finset.range (m + 1), Q j ^ 2 ≤ ‖x‖ ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans
      (norm_landweberStep_pow_apply_sq_add_sum_le K ha haK (m + 1) x)
  calc a ^ 2 * ‖∑ j ∈ Finset.range (m + 1), K ((landweberStep K a ^ j) x)‖ ^ 2
      ≤ a ^ 2 * (∑ j ∈ Finset.range (m + 1), Q j) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ a ^ 2 * ((m + 1) * ∑ j ∈ Finset.range (m + 1), Q j ^ 2) := by gcongr
    _ = (a * (m + 1)) * (a * ∑ j ∈ Finset.range (m + 1), Q j ^ 2) := by ring
    _ ≤ a * (m + 1) * ‖x‖ ^ 2 := by gcongr

end TauCeti
