/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Stiefel.Pullback
public import TauCeti.Analysis.Matrix.Stiefel.Gradient
import TauCeti.Analysis.Matrix.Polar.Stiefel.Basic

/-!
# Gradient descent with the Stiefel polar retraction

Project the ambient gradient onto the tangent space at the current point, then take the
polar factor after stepping along the negative projected gradient. If the initial matrix has
orthonormal columns, every iterate does, for any real step size.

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

namespace TauCeti

variable [DecidableEq n]

/-- Polar gradient descent from `X₀` with ambient gradient field `g` and step size `η`. -/
noncomputable def polarStepSeq (g : Matrix m n ℝ → Matrix m n ℝ) (η : ℝ)
    (X₀ : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  (fun X : Matrix m n ℝ ↦ (X + (-η) • X.stiefelProj (g X)).polarFactor)^[k] X₀

variable (g : Matrix m n ℝ → Matrix m n ℝ) (η : ℝ) (X₀ : Matrix m n ℝ)

/-- The `k`-th polar iterate is the `k`-fold application of the projected update. -/
theorem polarStepSeq_def (k : ℕ) :
    polarStepSeq g η X₀ k =
      (fun X : Matrix m n ℝ ↦ (X + (-η) • X.stiefelProj (g X)).polarFactor)^[k] X₀ := (rfl)

@[simp]
theorem polarStepSeq_zero : polarStepSeq g η X₀ 0 = X₀ := (rfl)

/-- One iteration: project the ambient gradient, take the step and retract. -/
theorem polarStepSeq_succ (k : ℕ) :
    polarStepSeq g η X₀ (k + 1) =
      (polarStepSeq g η X₀ k +
        (-η) • (polarStepSeq g η X₀ k).stiefelProj (g (polarStepSeq g η X₀ k))).polarFactor :=
  Function.iterate_succ_apply' _ k X₀

/-- Starting from `Xᵀ * X = 1`, the iteration preserves orthonormal columns for every
ambient vector field and every real step size. -/
@[simp]
theorem transpose_polarStepSeq_mul_self {X : Matrix m n ℝ} (hX : Xᵀ * X = 1) (k : ℕ) :
    (polarStepSeq g η X k)ᵀ * polarStepSeq g η X k = 1 := by
  let S := {Y : Matrix m n ℝ | Yᵀ * Y = 1}
  have hm : Set.MapsTo (fun Y : Matrix m n ℝ ↦
      (Y + (-η) • Y.stiefelProj (g Y)).polarFactor) S S := by
    intro Y hY
    exact transpose_polarFactor_add_mul_self_eq_one_of_tangent _ hY
      (transpose_mul_smul_stiefelProj_add hY _ _)
  exact hm.iterate k (show X ∈ S from hX)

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
    real_inner_self_eq_norm_sq] at h
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs] at h
  linarith

private theorem half_step_le_weight {η L G : ℝ} (hη : 0 ≤ η) (hηL : η * (L + G) ≤ 1) :
    η / 2 ≤ η * (1 - η * (L + G) / 2) := by
  linarith only [mul_le_mul_of_nonneg_left hηL hη]

/-- For a nonnegative step with `η * (L + G) ≤ 1`, the cost drops by at least `η / 2`
times the squared norm of the projected gradient at the current iterate. -/
theorem apply_polarStepSeq_succ_le (hf : SmoothOnOpBall f g L G)
    (hX : X₀ᵀ * X₀ = 1) (hη : 0 ≤ η) (hηL : η * (L + G) ≤ 1) (k : ℕ) :
    f (polarStepSeq g η X₀ (k + 1)) ≤ f (polarStepSeq g η X₀ k) -
      η / 2 * ‖(polarStepSeq g η X₀ k).stiefelProj (g (polarStepSeq g η X₀ k))‖ ^ 2 := by
  rw [polarStepSeq_succ]
  exact (hf.apply_polarFactor_sub_stiefelProj_le (transpose_polarStepSeq_mul_self g η hX k) η).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (half_step_le_weight hη hηL) (sq_nonneg _)) _)

/-- **Accumulated decrease.** The observed difference `f X₀ - f Xₖ` bounds the sum of
squared projected gradient norms multiplied by `η * (1 - η * (L + G) / 2)`. Only a positive
coefficient gives an upper bound on the unweighted sum by division. -/
theorem mul_sum_sq_norm_stiefelProj_le (hf : SmoothOnOpBall f g L G)
    (hX : X₀ᵀ * X₀ = 1) (η : ℝ) (k : ℕ) :
    η * (1 - η * (L + G) / 2) *
      ∑ i ∈ range k, ‖(polarStepSeq g η X₀ i).stiefelProj (g (polarStepSeq g η X₀ i))‖ ^ 2 ≤
        f X₀ - f (polarStepSeq g η X₀ k) := by
  have hsum := Finset.sum_range_sub' (fun i ↦ f (polarStepSeq g η X₀ i)) k
  simp only [polarStepSeq_zero] at hsum
  rw [mul_sum, ← hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [le_sub_comm, polarStepSeq_succ]
  exact hf.apply_polarFactor_sub_stiefelProj_le (transpose_polarStepSeq_mul_self g η hX i) η

/-- With a lower bound on the cost and `0 < η`, `η * (L + G) ≤ 1`, the sum of squared
projected gradient norms is at most twice the initial cost gap divided by `η`. -/
theorem sum_sq_norm_stiefelProj_le (hf : SmoothOnOpBall f g L G)
    {flow : ℝ} (hlow : ∀ A ∈ opUnitBall m n, flow ≤ f A)
    (hX : X₀ᵀ * X₀ = 1) (hη : 0 < η) (hηL : η * (L + G) ≤ 1) (k : ℕ) :
    ∑ i ∈ range k, ‖(polarStepSeq g η X₀ i).stiefelProj (g (polarStepSeq g η X₀ i))‖ ^ 2 ≤
      2 * (f X₀ - flow) / η := by
  have hl := hlow _ (mem_opUnitBall_of_transpose_mul_self_eq_one
    (transpose_polarStepSeq_mul_self g η hX k))
  have hs := (hf.mul_sum_sq_norm_stiefelProj_le hX η k).trans (sub_le_sub_left hl _)
  have hle : η / 2 * ∑ i ∈ range k,
      ‖(polarStepSeq g η X₀ i).stiefelProj (g (polarStepSeq g η X₀ i))‖ ^ 2 ≤ f X₀ - flow :=
    (mul_le_mul_of_nonneg_right (half_step_le_weight hη.le hηL)
      (sum_nonneg fun i _ ↦ sq_nonneg _)).trans hs
  rw [le_div_iff₀ hη]
  linarith only [hle]

/-- **Finite-time stationarity bound.** Some squared projected gradient norm among the
first `k` steps, multiplied by `k` and the coefficient `η * (1 - η * (L + G) / 2)`, is at
most `f X₀ - f Xₖ`. Dividing gives an upper bound on the norm squared only when this
coefficient is positive. -/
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
