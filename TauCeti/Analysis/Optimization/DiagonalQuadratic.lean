/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.DiagonalQuadratic
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Diagonal quadratics on Euclidean space as objective functions

The diagonal quadratic `x ↦ ∑ i, d i * x i ^ 2 / 2` on `EuclideanSpace ℝ ι` is the function
`TauCeti.diagonalQuadratic d` of the coordinates of `x`. Its gradient at `x` has coordinates
`d i * x i`, so gradient descent with step size `η` multiplies the coordinate `i` by `1 - η * d i`
at each step, and the step is `c`-Lipschitz exactly when every `|1 - η * d i| ≤ c`. It is
`μ`-strongly convex when every `d i ≥ μ`, and `K`-smooth when every `|d i| ≤ K`. These functions
are the standard test problems for the rates of first-order methods.

## Main definitions

* `TauCeti.euclideanDiagonalQuadratic`: the function `x ↦ ∑ i, d i * x i ^ 2 / 2` on
  `EuclideanSpace ℝ ι`.

## Main results

* `TauCeti.hasGradientAt_euclideanDiagonalQuadratic`: its gradient.
* `TauCeti.lipschitzWith_gradientStep_euclideanDiagonalQuadratic_iff`: the gradient step is
  `c`-Lipschitz exactly when `|1 - η * d i| ≤ c` for every `i`, so the largest of these factors is
  its exact Lipschitz constant.
* `TauCeti.gradientDescent_euclideanDiagonalQuadratic`: the iterates of gradient descent on it.
* `TauCeti.strongConvexOn_euclideanDiagonalQuadratic`: its strong convexity.
* `TauCeti.lipschitzSmoothWith_euclideanDiagonalQuadratic`: its smoothness.
-/

public section

open scoped NNReal Gradient

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The diagonal quadratic `∑ i, d i * x i ^ 2 / 2` on `EuclideanSpace ℝ ι`: the function
`TauCeti.diagonalQuadratic d` of the coordinates. -/
noncomputable def euclideanDiagonalQuadratic (d : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  diagonalQuadratic d x.ofLp

theorem euclideanDiagonalQuadratic_apply (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanDiagonalQuadratic d x = ∑ i, d i * x i ^ 2 / 2 :=
  diagonalQuadratic_apply d x.ofLp

@[simp]
theorem euclideanDiagonalQuadratic_zero (d : ι → ℝ) : euclideanDiagonalQuadratic d 0 = 0 := by
  simp [euclideanDiagonalQuadratic_apply]

/-- For nonnegative entries, `0` minimizes `euclideanDiagonalQuadratic d`. -/
theorem euclideanDiagonalQuadratic_zero_le {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (y : EuclideanSpace ℝ ι) :
    euclideanDiagonalQuadratic d 0 ≤ euclideanDiagonalQuadratic d y := by
  rw [euclideanDiagonalQuadratic_zero, euclideanDiagonalQuadratic_apply]
  exact Finset.sum_nonneg fun i _ ↦ by have := hd i; positivity

/-- The gradient of `euclideanDiagonalQuadratic d` at `x` has coordinates `d i * x i`. -/
theorem hasGradientAt_euclideanDiagonalQuadratic (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (euclideanDiagonalQuadratic d) (WithLp.toLp 2 fun i ↦ d i * x i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_diagonalQuadratic d x.ofLp).comp x
    (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) 2 x)).congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

@[simp]
theorem gradient_euclideanDiagonalQuadratic (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ∇ (euclideanDiagonalQuadratic d) x = WithLp.toLp 2 fun i ↦ d i * x i :=
  (hasGradientAt_euclideanDiagonalQuadratic d x).gradient

/-- A gradient step of size `η` on `euclideanDiagonalQuadratic d` multiplies the coordinate `i` by
`1 - η * d i`. -/
theorem gradientStep_euclideanDiagonalQuadratic (d : ι → ℝ) (η : ℝ) (x : EuclideanSpace ℝ ι) :
    gradientStep (euclideanDiagonalQuadratic d) η x =
      WithLp.toLp 2 fun i ↦ (1 - η * d i) * x i := by
  rw [gradientStep_def, gradient_euclideanDiagonalQuadratic]
  ext i
  simp
  ring

/-- A gradient step of size `η` on `euclideanDiagonalQuadratic d` is `c`-Lipschitz exactly when
every coordinate factor `|1 - η * d i|` is at most `c`. So its smallest Lipschitz constant is the
largest of these factors. -/
theorem lipschitzWith_gradientStep_euclideanDiagonalQuadratic_iff {d : ι → ℝ} {η : ℝ} {c : ℝ≥0} :
    LipschitzWith c (gradientStep (euclideanDiagonalQuadratic d) η) ↔
      ∀ i, |1 - η * d i| ≤ c := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ lipschitzWith_iff_norm_sub_le.2 fun x y ↦ ?_⟩
  · have hle := (PiLp.norm_apply_le _ i).trans
      (h.norm_sub_le (EuclideanSpace.single i (1 : ℝ)) 0)
    simpa [gradientStep_euclideanDiagonalQuadratic] using hle
  · rw [gradientStep_euclideanDiagonalQuadratic, gradientStep_euclideanDiagonalQuadratic]
    refine PiLp.norm_le_mul_of_forall_norm_le_mul fun i ↦ ?_
    simp only [PiLp.sub_apply, ← mul_sub, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

/-- The iterates of gradient descent with step size `η` on `euclideanDiagonalQuadratic d`. -/
theorem gradientDescent_euclideanDiagonalQuadratic (d : ι → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) :
    gradientDescent (euclideanDiagonalQuadratic d) η x₀ k =
      WithLp.toLp 2 fun i ↦ (1 - η * d i) ^ k * x₀ i := by
  ext i
  have h : Function.Semiconj (fun x : EuclideanSpace ℝ ι ↦ x i)
      (gradientStep (euclideanDiagonalQuadratic d) η) ((1 - η * d i) * ·) := fun x ↦ by
    simp [gradientStep_euclideanDiagonalQuadratic]
  simpa [gradientDescent_def] using h.iterate_right k x₀

/-- If every entry of `d` is at least `μ`, then `euclideanDiagonalQuadratic d` is `μ`-strongly
convex. -/
theorem strongConvexOn_euclideanDiagonalQuadratic {d : ι → ℝ} {μ : ℝ} (hd : ∀ i, μ ≤ d i) :
    StrongConvexOn Set.univ μ (euclideanDiagonalQuadratic d) := by
  rw [strongConvexOn_iff_convex]
  have h : (fun x ↦ euclideanDiagonalQuadratic d x - μ / 2 * ‖x‖ ^ 2) =
      fun x ↦ ∑ i ∈ Finset.univ, ((d i - μ) / 2) •
        (fun t : ℝ ↦ t ^ 2) (EuclideanSpace.proj (𝕜 := ℝ) i x) := by
    funext x
    simp only [euclideanDiagonalQuadratic_apply, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring
  rw [h]
  exact convexOn_sum convex_univ fun i _ ↦ ((Even.convexOn_pow even_two).comp_linearMap
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ)).smul
    (div_nonneg (sub_nonneg.2 (hd i)) zero_le_two)

/-- If every entry of `d` has absolute value at most `K`, then `euclideanDiagonalQuadratic d` is
`K`-smooth. -/
theorem lipschitzSmoothWith_euclideanDiagonalQuadratic {d : ι → ℝ} {K : ℝ≥0}
    (hd : ∀ i, |d i| ≤ K) : LipschitzSmoothWith ℝ K (euclideanDiagonalQuadratic d) := by
  refine .of_lipschitzWith_gradient
    (fun x ↦ (hasGradientAt_euclideanDiagonalQuadratic d x).differentiableAt)
    (lipschitzWith_iff_norm_sub_le.2 fun x y ↦ ?_)
  rw [gradient_euclideanDiagonalQuadratic, gradient_euclideanDiagonalQuadratic]
  refine PiLp.norm_le_mul_of_forall_norm_le_mul fun i ↦ ?_
  simp only [PiLp.sub_apply, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _)

end TauCeti
