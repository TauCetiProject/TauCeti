/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Stiefel.Pullback
import TauCeti.Analysis.Matrix.Polar.Stiefel.Basic

/-!
# Gradient descent with the Stiefel polar retraction

Project the ambient gradient onto the tangent space at the current point, then take the
polar factor after stepping along the negative projected gradient. The iterates have
orthonormal columns for every real step size.

For a smooth cost on the operator-norm unit ball, the pullback estimate gives a decrease
coefficient `η (1 - η (L + G) / 2)`. We keep this coefficient when summing over the
iterates. For `0 < η` and `η (L + G) < 2` the projected gradients tend to zero.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3.
* N. Boumal, P.-A. Absil and C. Cartis, *Global rates of convergence for nonconvex
  optimization on manifolds*, IMA J. Numer. Anal. 39 (2019), 1–33, §2.1.
-/

public section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n]

namespace Matrix

/-- Orthogonal projection of `Y` onto the Stiefel tangent space at `X` when `Xᵀ X = 1`. -/
noncomputable def stiefelProj (X Y : Matrix m n ℝ) : Matrix m n ℝ :=
  Y - X * ((1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X))

/-- Formula for the tangent projection. -/
theorem stiefelProj_def (X Y : Matrix m n ℝ) :
    X.stiefelProj Y = Y - X * ((1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X)) := (rfl)

/-- The projection preserves the Frobenius pairing with every tangent direction, even
without assuming that the base matrix has orthonormal columns. -/
theorem frobenius_inner_stiefelProj_left (X Y : Matrix m n ℝ) {Z : Matrix m n ℝ}
    (hZ : Xᵀ * Z + Zᵀ * X = 0) : ⟪X.stiefelProj Y, Z⟫_ℝ = ⟪Y, Z⟫_ℝ := by
  let S := (1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X)
  have hS : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [S, transpose_smul, transpose_add, transpose_mul, transpose_transpose]
    rw [add_comm]
  have hskew : (Xᴴ * Z)ᴴ = -(Xᴴ * Z) := by
    rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose]
    exact eq_neg_of_add_eq_zero_right hZ
  have hz : ⟪X * S, Z⟫_ℝ = 0 := by
    rw [real_inner_comm, ← frobenius_inner_conjTranspose_mul_left, real_inner_comm]
    exact hS.frobenius_real_inner_eq_zero_of_conjTranspose_eq_neg hskew
  rw [stiefelProj_def, inner_sub_left, hz, sub_zero]

/-- Projected directions satisfy the Stiefel tangency equation. -/
theorem transpose_mul_stiefelProj_add [DecidableEq n] {X : Matrix m n ℝ} (hX : Xᵀ * X = 1)
    (Y : Matrix m n ℝ) : Xᵀ * X.stiefelProj Y + (X.stiefelProj Y)ᵀ * X = 0 := by
  have hS : ((1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X))ᵀ =
      (1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X) := by
    rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  rw [stiefelProj_def, Matrix.mul_sub, ← Matrix.mul_assoc, hX, one_mul, transpose_sub,
    transpose_mul, hS, Matrix.sub_mul, Matrix.mul_assoc, hX, mul_one, sub_add_sub_comm,
    ← add_smul]
  norm_num

/-- The scaled projected gradient is a tangent step. -/
theorem transpose_mul_smul_stiefelProj_add [DecidableEq n] {X : Matrix m n ℝ} (hX : Xᵀ * X = 1)
    (a : ℝ) (Y : Matrix m n ℝ) :
    Xᵀ * (a • X.stiefelProj Y) + (a • X.stiefelProj Y)ᵀ * X = 0 := by
  rw [Matrix.mul_smul, transpose_smul, Matrix.smul_mul, ← smul_add,
    transpose_mul_stiefelProj_add hX, smul_zero]

end Matrix

namespace TauCeti

variable [DecidableEq n]

/-- Polar gradient descent from `X₀` with ambient gradient field `g` and step size `η`. -/
noncomputable def polarStepSeq (g : Matrix m n ℝ → Matrix m n ℝ) (η : ℝ)
    (X₀ : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  Nat.rec X₀ (fun _ X ↦ (X + (-η) • X.stiefelProj (g X)).polarFactor) k

variable (g : Matrix m n ℝ → Matrix m n ℝ) (η : ℝ) (X₀ : Matrix m n ℝ)

@[simp]
theorem polarStepSeq_zero : polarStepSeq g η X₀ 0 = X₀ := (rfl)

/-- One iteration: project the ambient gradient, take the step and retract. -/
theorem polarStepSeq_succ (k : ℕ) :
    polarStepSeq g η X₀ (k + 1) =
      (polarStepSeq g η X₀ k +
        (-η) • (polarStepSeq g η X₀ k).stiefelProj (g (polarStepSeq g η X₀ k))).polarFactor :=
  (rfl)

/-- Every iterate has orthonormal columns, independently of the field and step size. -/
theorem transpose_polarStepSeq_mul_self {X : Matrix m n ℝ} (hX : Xᵀ * X = 1) (k : ℕ) :
    (polarStepSeq g η X k)ᵀ * polarStepSeq g η X k = 1 := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [polarStepSeq_succ]
    exact transpose_polarFactor_add_mul_self_eq_one_of_tangent _ ih
      (transpose_mul_smul_stiefelProj_add ih _ _)

variable {g η X₀} {f : Matrix m n ℝ → ℝ} {L G : ℝ}

namespace SmoothOnOpBall

/-- **One polar step.** For the projected gradient `D`, the linear term in the pullback
estimate is exactly `-η ‖D‖²`. The inequality holds for any real step size. -/
theorem apply_polarFactor_sub_stiefelProj_le (hf : SmoothOnOpBall f g L G)
    {X : Matrix m n ℝ} (hX : Xᵀ * X = 1) (η : ℝ) :
    f (X + (-η) • X.stiefelProj (g X)).polarFactor ≤
      f X - η * (1 - η * (L + G) / 2) * ‖X.stiefelProj (g X)‖ ^ 2 := by
  have h := hf.apply_polarFactor_add_le_add_trace_add_mul_sq_of_tangent hX
    (transpose_mul_smul_stiefelProj_add hX (-η) (g X))
  rw [← frobenius_real_inner_eq_trace_transpose_mul, real_inner_smul_right,
    ← frobenius_inner_stiefelProj_left X (g X) (transpose_mul_stiefelProj_add hX (g X)),
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs] at h
  linarith

/-- **Accumulated decrease.** The terminal cost itself bounds the sum; no global
lower bound on the objective or step size restriction is needed. -/
theorem mul_sum_sq_norm_stiefelProj_le (hf : SmoothOnOpBall f g L G)
    (hX : X₀ᵀ * X₀ = 1) (η : ℝ) (k : ℕ) :
    η * (1 - η * (L + G) / 2) *
      ∑ i ∈ range k, ‖(polarStepSeq g η X₀ i).stiefelProj (g (polarStepSeq g η X₀ i))‖ ^ 2 ≤
        f X₀ - f (polarStepSeq g η X₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, polarStepSeq_succ]
    linear_combination ih +
      hf.apply_polarFactor_sub_stiefelProj_le (transpose_polarStepSeq_mul_self g η hX k) η

/-- **Finite-time stationarity bound.** Some projected gradient among the first `k`
steps satisfies the average bound with the observed decrease in the cost. -/
theorem exists_mul_sq_norm_stiefelProj_le (hf : SmoothOnOpBall f g L G)
    (hX : X₀ᵀ * X₀ = 1) (η : ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ i < k, k * (η * (1 - η * (L + G) / 2)) *
      ‖(polarStepSeq g η X₀ i).stiefelProj (g (polarStepSeq g η X₀ i))‖ ^ 2 ≤
        f X₀ - f (polarStepSeq g η X₀ k) := by
  have hle : ∑ i ∈ range k, k * (η * (1 - η * (L + G) / 2)) *
      ‖(polarStepSeq g η X₀ i).stiefelProj (g (polarStepSeq g η X₀ i))‖ ^ 2 ≤
        ∑ _i ∈ range k, (f X₀ - f (polarStepSeq g η X₀ k)) := by
    rw [← mul_sum, mul_assoc, sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hf.mul_sum_sq_norm_stiefelProj_le hX η k) (by positivity)
  obtain ⟨i, hi, h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hk.ne') hle
  exact ⟨i, mem_range.mp hi, h⟩

/-- **Square summability.** The projected gradients tend to zero for every positive
step size with `η (L + G) < 2`. The uniform bound uses the diameter of the Stiefel
manifold and the gradient bound `G`, without requiring a supplied lower bound on `f`. -/
theorem exists_hasSum_sq_norm_stiefelProj_le (hf : SmoothOnOpBall f g L G)
    (hX : X₀ᵀ * X₀ = 1) (hη : 0 < η) (hηL : η * (L + G) < 2) :
    ∃ s : ℝ, HasSum (fun i ↦
        ‖(polarStepSeq g η X₀ i).stiefelProj (g (polarStepSeq g η X₀ i))‖ ^ 2) s ∧
      η * (1 - η * (L + G) / 2) * s ≤ 2 * G * ‖(1 : Matrix n n ℝ)‖ := by
  have hN : ∀ X : Matrix m n ℝ, Xᵀ * X = 1 → ‖X‖ = ‖(1 : Matrix n n ℝ)‖ := by
    intro X h
    have hc : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
    simpa only [Matrix.mul_one] using
      frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hc (1 : Matrix n n ℝ)
  let d := fun i ↦ ‖(polarStepSeq g η X₀ i).stiefelProj (g (polarStepSeq g η X₀ i))‖ ^ 2
  let c := η * (1 - η * (L + G) / 2)
  have hc : 0 < c := mul_pos hη (by linarith)
  have hle (k : ℕ) : c * ∑ i ∈ range k, d i ≤ 2 * G * ‖(1 : Matrix n n ℝ)‖ := by
    have hk := transpose_polarStepSeq_mul_self g η hX k
    have hb := hf.abs_sub_le (mem_opUnitBall_of_transpose_mul_self_eq_one hk)
      (mem_opUnitBall_of_transpose_mul_self_eq_one hX)
    refine (hf.mul_sum_sq_norm_stiefelProj_le hX η k).trans ((le_abs_self _).trans (hb.trans ?_))
    have ht := mul_le_mul_of_nonneg_left (norm_sub_le X₀ (polarStepSeq g η X₀ k)) hf.bound_nonneg
    rw [hN _ hX, hN _ hk] at ht
    linarith
  have hs : Summable d := summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ (le_div_iff₀' hc).mpr (hle k))
  exact ⟨_, hs.hasSum, le_of_tendsto (hs.hasSum.tendsto_sum_nat.const_mul c)
    (Eventually.of_forall hle)⟩

end SmoothOnOpBall

end TauCeti
