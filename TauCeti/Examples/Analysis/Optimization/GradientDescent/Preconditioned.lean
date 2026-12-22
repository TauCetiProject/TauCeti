/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
public import TauCeti.Analysis.Optimization.GradientDescent.Preconditioned
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.InnerProductSpace.Calculus

/-!
# Examples of preconditioned gradient descent

With the identity preconditioner and `p = 1`, the scaled gradient is the gradient: the
preconditioned step is the gradient step, its sufficient decrease is that of a gradient step with
`η * K ≤ 1`, and the bound on the sum is the bound for gradient descent.

A well-chosen preconditioner does much better than the step bound `η * K ≤ p` suggests. If `f` is
the quadratic form `x ↦ ⟪P x, x⟫ / 2` of a symmetric invertible operator `P`, then its gradient is
`P x`, so the scaled gradient `P.symm (∇ f x)` is `x` itself
(`TauCeti.Examples.Preconditioned.symm_gradient_inner_self_div_two`): preconditioned descent with
step `η` multiplies the iterate by `1 - η`, and the step `1` reaches the critical point `0` in one
step. On the Euclidean plane, with `P = diag(1, 100)` and `f x = (x₀ ^ 2 + 100 * x₁ ^ 2) / 2`,
the best constants in the hypotheses of
`TauCeti.LipschitzSmoothWith.apply_sub_smul_symm_gradient_le` are `p = 1` and `K = 100`, so its
step bound `η * K ≤ p` forces `η ≤ 1 / 100`. The step `1` nevertheless reaches the minimizer `0`,
and at it the sufficient decrease inequality is an equality: the threshold `p / K` is not sharp.

The declarations about quadratic forms and `diagP` are in the namespace
`TauCeti.Examples.Preconditioned`.

## References

* D. P. Bertsekas, *Nonlinear programming*, 2nd ed., Athena Scientific, 1999, Section 1.2
  (scaled gradient methods; scaling by the Hessian is Newton's method, exact on quadratics).
-/

public section

open TauCeti Finset
open scoped Matrix.Norms.L2Operator
open scoped NNReal InnerProductSpace Gradient

section Identity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ} {η m : ℝ}

/-- With the identity preconditioner, preconditioned sufficient decrease is the sufficient
decrease of a gradient step with `η * K ≤ 1`. -/
example (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 1) (x : E) :
    f (gradientStep f η x) ≤ f x - η / 2 * ‖∇ f x‖ ^ 2 := by
  simpa [gradientStep_def, real_inner_self_eq_norm_sq] using
    hf.apply_sub_smul_symm_gradient_le (P := .refl ℝ E) (p := 1) (fun v ↦ by simp) hη hηK x

/-- With the identity preconditioner, `TauCeti.preconditioned_sum_le` is the bound on the squared
gradient norms along gradient descent. -/
example (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K ≤ 1)
    (x₀ : E) (k : ℕ) :
    ∑ i ∈ range k, ‖∇ f (gradientDescent f η x₀ i)‖ ^ 2 ≤ 2 * (f x₀ - m) / η := by
  simpa [real_inner_self_eq_norm_sq] using
    preconditioned_sum_le hf hm (.refl ℝ E) (p := 1) (fun v ↦ by simp) hη hηK
      (gradientDescent f η x₀) (fun i ↦ by simp [gradientStep_def]) k

end Identity

namespace TauCeti.Examples.Preconditioned

/-! ### Preconditioning a quadratic form by its own operator -/

section QuadraticForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a symmetric invertible operator `P`, the gradient of the quadratic form
`x ↦ ⟪P x, x⟫ / 2` at `x` is `P x`. -/
theorem gradient_inner_self_div_two {P : E ≃L[ℝ] E}
    (hP : ((P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    ∇ (fun y ↦ ⟪P y, y⟫_ℝ / 2) x = P x :=
  (hP.hasGradientAt_inner_apply_self_div_two x).gradient

/-- For a symmetric invertible operator `P`, the scaled gradient `P.symm (∇ f x)` of the quadratic
form `f x = ⟪P x, x⟫ / 2` is `x`. -/
theorem symm_gradient_inner_self_div_two {P : E ≃L[ℝ] E}
    (hP : ((P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    P.symm (∇ (fun y ↦ ⟪P y, y⟫_ℝ / 2) x) = x := by
  rw [gradient_inner_self_div_two hP, ContinuousLinearEquiv.symm_apply_apply]

/-- For a symmetric invertible operator `P`, preconditioned descent with preconditioner `P` and
step `η` on `x ↦ ⟪P x, x⟫ / 2` multiplies the iterate by `1 - η`. -/
theorem sub_smul_symm_gradient_inner_self_div_two {P : E ≃L[ℝ] E}
    (hP : ((P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) (η : ℝ) (x : E) :
    x - η • P.symm (∇ (fun y ↦ ⟪P y, y⟫_ℝ / 2) x) = (1 - η) • x := by
  rw [symm_gradient_inner_self_div_two hP, sub_smul, one_smul]

/-- With step `1` the iteration reaches `0` in one step, from every starting point. -/
example {P : E ≃L[ℝ] E} (hP : ((P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    x - (1 : ℝ) • P.symm (∇ (fun y ↦ ⟪P y, y⟫_ℝ / 2) x) = 0 := by
  rw [sub_smul_symm_gradient_inner_self_div_two hP, sub_self, zero_smul]

end QuadraticForm

/-! ### The preconditioner `diag(1, 100)` -/

open Matrix

/-- The preconditioner `diag(1, 100)` on the Euclidean plane. -/
noncomputable def diagP : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  .ofContinuousLinearMap (toEuclideanCLM (𝕜 := ℝ) (diagonal ![1, 100]))
    (toEuclideanCLM (𝕜 := ℝ) (diagonal ![1, 1 / 100]))
    (ContinuousLinearMap.ext fun v ↦ by
      ext i
      fin_cases i <;> simp [mulVec_diagonal])
    (ContinuousLinearMap.ext fun v ↦ by
      ext i
      fin_cases i <;> simp [mulVec_diagonal])

/-- As a continuous linear map, `diagP` is the operator of the matrix `diag(1, 100)`. -/
theorem coe_diagP :
    (diagP : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      toEuclideanCLM (𝕜 := ℝ) (diagonal ![1, 100]) :=
  (rfl)

/-- `diagP` multiplies the second coordinate by `100`. -/
theorem diagP_apply (v : EuclideanSpace ℝ (Fin 2)) : diagP v = !₂[v 0, 100 * v 1] := by
  ext i
  fin_cases i <;> simp [diagP, mulVec_diagonal]

/-- `diagP` is symmetric. -/
theorem isSymmetric_diagP :
    ((diagP : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
  coe_diagP ▸ isSymmetric_toEuclideanLin_iff.2 (isHermitian_diagonal _)

/-- The quadratic form of `diagP` is `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2`. -/
theorem inner_diagP_self_div_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪diagP x, x⟫_ℝ / 2 = (x 0 ^ 2 + 100 * x 1 ^ 2) / 2 := by
  rw [diagP_apply]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

/-- **The best lower bound of `diagP` is `p = 1`.** The bound `p * ‖v‖ ^ 2 ≤ ⟪diagP v, v⟫` holds for
every `v` exactly when `p ≤ 1`. -/
theorem forall_mul_norm_sq_le_inner_diagP_iff {p : ℝ} :
    (∀ v, p * ‖v‖ ^ 2 ≤ ⟪diagP v, v⟫_ℝ) ↔ p ≤ 1 := by
  have hform (v : EuclideanSpace ℝ (Fin 2)) : ⟪diagP v, v⟫_ℝ = v 0 ^ 2 + 100 * v 1 ^ 2 := by
    linarith [inner_diagP_self_div_two v]
  have hnorm (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  refine ⟨fun h ↦ ?_, fun hp v ↦ ?_⟩
  · simpa [hform, hnorm] using h !₂[1, 0]
  · rw [hform, hnorm]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- The quadratic `x ↦ ⟪diagP x, x⟫ / 2` is `100`-smooth. -/
theorem lipschitzSmoothWith_inner_diagP :
    LipschitzSmoothWith ℝ 100 fun x ↦ ⟪diagP x, x⟫_ℝ / 2 := by
  refine (ContinuousLinearMap.lipschitzSmoothWith_inner_self_div_two
    (diagP : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).mono ?_
  -- The operator norm of a diagonal matrix is the largest absolute value of its entries.
  rw [coe_diagP, ← cstar_nnNorm_def, l2_opNNNorm_diagonal, pi_nnNorm_le_iff]
  intro i
  fin_cases i <;> norm_num

/-- **The best smoothness constant is `K = 100`.** If `x ↦ ⟪diagP x, x⟫ / 2` is `K`-smooth, then
`100 ≤ K`: the quadratic upper bound at `0` fails along the second axis for smaller `K`. -/
theorem le_of_lipschitzSmoothWith_inner_diagP {K : ℝ≥0}
    (hf : LipschitzSmoothWith ℝ K fun x ↦ ⟪diagP x, x⟫_ℝ / 2) : 100 ≤ (K : ℝ) := by
  have h := hf.le_add_inner_gradient_add 0 !₂[0, 1]
  rw [gradient_inner_self_div_two isSymmetric_diagP, map_zero, inner_zero_left, zero_div,
    inner_zero_left, zero_add, zero_add, inner_diagP_self_div_two, sub_zero] at h
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
  linarith

/-- **The step bound only allows `η ≤ 1 / 100`.** Whatever constants `p` and `K` satisfy the
hypotheses of `TauCeti.LipschitzSmoothWith.apply_sub_smul_symm_gradient_le` for `diagP` and its
quadratic form, its step bound `η * K ≤ p` forces `η ≤ 1 / 100`. -/
theorem le_one_div_hundred_of_mul_le {p η : ℝ} {K : ℝ≥0}
    (hf : LipschitzSmoothWith ℝ K fun x ↦ ⟪diagP x, x⟫_ℝ / 2)
    (hP : ∀ v, p * ‖v‖ ^ 2 ≤ ⟪diagP v, v⟫_ℝ) (hηK : η * K ≤ p) : η ≤ 1 / 100 := by
  have hp := forall_mul_norm_sq_le_inner_diagP_iff.1 hP
  have hK := le_of_lipschitzSmoothWith_inner_diagP hf
  rcases le_or_gt η 0 with hη | hη
  · linarith
  · nlinarith

/-- At the step `1 / 100` the hypotheses hold with `p = 1` and `K = 100`, and
`TauCeti.preconditioned_sum_le` bounds the scaled gradients along the iteration. -/
example (x : ℕ → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ i, x (i + 1) = x i - (1 / 100 : ℝ) •
      diagP.symm (∇ (fun y ↦ ⟪diagP y, y⟫_ℝ / 2) (x i))) (k : ℕ) :
    ∑ i ∈ range k, ⟪∇ (fun y ↦ ⟪diagP y, y⟫_ℝ / 2) (x i),
      diagP.symm (∇ (fun y ↦ ⟪diagP y, y⟫_ℝ / 2) (x i))⟫_ℝ ≤
      2 * (⟪diagP (x 0), x 0⟫_ℝ / 2 - 0) / (1 / 100) :=
  preconditioned_sum_le lipschitzSmoothWith_inner_diagP
    (fun y ↦ by rw [inner_diagP_self_div_two]; positivity) diagP
    (forall_mul_norm_sq_le_inner_diagP_iff.2 le_rfl) (by norm_num) (by norm_num) x hx k

/-- **The step `1` is exact.** Preconditioned by `diagP`, one step of size `1` from any point
reaches `0`, the minimizer of `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2`, although the step bound only allows
`η ≤ 1 / 100`. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    x - (1 : ℝ) • diagP.symm (∇ (fun y ↦ ⟪diagP y, y⟫_ℝ / 2) x) = 0 ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), ⟪diagP 0, 0⟫_ℝ / 2 ≤ ⟪diagP y, y⟫_ℝ / 2 := by
  refine ⟨by rw [sub_smul_symm_gradient_inner_self_div_two isSymmetric_diagP, sub_self,
    zero_smul], fun y ↦ ?_⟩
  rw [map_zero, inner_zero_left, zero_div, inner_diagP_self_div_two]
  positivity

/-- **The threshold `p / K` is not sharp.** At the step `1`, which violates `η * K ≤ p` for every
admissible `p` and `K`, the sufficient decrease inequality of
`TauCeti.LipschitzSmoothWith.apply_sub_smul_symm_gradient_le` still holds, with equality. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    (fun y ↦ ⟪diagP y, y⟫_ℝ / 2) (x - (1 : ℝ) • diagP.symm (∇ (fun y ↦ ⟪diagP y, y⟫_ℝ / 2) x)) =
      ⟪diagP x, x⟫_ℝ / 2 - 1 / 2 * ⟪∇ (fun y ↦ ⟪diagP y, y⟫_ℝ / 2) x,
        diagP.symm (∇ (fun y ↦ ⟪diagP y, y⟫_ℝ / 2) x)⟫_ℝ := by
  rw [sub_smul_symm_gradient_inner_self_div_two isSymmetric_diagP,
    symm_gradient_inner_self_div_two isSymmetric_diagP,
    gradient_inner_self_div_two isSymmetric_diagP, sub_self, zero_smul]
  simp only [map_zero, inner_zero_left, zero_div]
  ring

end TauCeti.Examples.Preconditioned
