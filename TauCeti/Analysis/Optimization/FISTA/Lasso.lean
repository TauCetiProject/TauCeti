/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.FISTA.Proximal
import TauCeti.Analysis.Optimization.LeastSquares
import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity

/-!
# FISTA for least squares with an ℓ¹ penalty

A least-squares objective has Lipschitz gradient with constant the square of the operator norm.
Together with the convexity of the objective and the closed proper convexity of the ℓ¹ penalty,
this gives the accelerated FISTA bound for the lasso.
-/

public section

open Set TauCeti
open scoped Gradient NNReal RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace TauCeti

/-- For the lasso, FISTA with step size η and η ‖A‖² ≤ 1 attains the accelerated
ℓ¹-penalized least-squares objective bound against any competitor point. -/
theorem _root_.ContinuousLinearMap.fista_leastSquares_l1_rate {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) {lam η : ℝ}
    (hlam : 0 ≤ lam) (hη : 0 < η) (hηK : η * ‖A‖ ^ 2 ≤ 1)
    (x₀ u : EuclideanSpace ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    let f := fun x : EuclideanSpace ℝ ι ↦ ‖A x - b‖ ^ 2 / 2
    let g := fun x : EuclideanSpace ℝ ι ↦ lam * ∑ j, |x j|
    let xk := (fista (prox (fun x ↦ (g x : EReal)) η ∘ gradientStep f η) x₀ k).1
    f xk + g xk ≤ f u + g u + 2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2) := by
  dsimp only
  have hg : ClosedProperConvex
      (fun x : EuclideanSpace ℝ ι ↦ ((lam * ∑ j, |x j| : ℝ) : EReal)) := by
    simpa only [EuclideanSpace.restrictedL1Norm_def] using
      EuclideanSpace.closedProperConvex_mul_restrictedL1Norm (Finset.univ : Finset ι) hlam
  have h := (A.toLinearMap.convexOn_leastSquares b).fista_rate
    (A.lipschitzSmoothWith_leastSquares b) hg hη
    (by simpa only [NNReal.coe_pow, coe_nnNorm] using hηK) x₀ u hk
  simpa only [← EReal.coe_add, EReal.coe_le_coe_iff, ContinuousLinearMap.coe_coe] using h

end TauCeti
