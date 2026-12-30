/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.FISTA.Proximal
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.ClosedProperConvex
import TauCeti.Analysis.Convex.StrictConvexSpace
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

namespace ContinuousLinearMap

/-- The least-squares objective is convex on any real seminormed space. -/
theorem convexOn_leastSquares {E' F' : Type*} [SeminormedAddCommGroup E']
    [NormedSpace ℝ E'] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    (A : E' →L[ℝ] F') (b : F') :
    ConvexOn ℝ univ (fun x ↦ ‖A x - b‖ ^ 2 / 2) := by
  have h := (convexOn_mul_norm_sq_add (E := F') convex_univ
    (by norm_num : (0 : ℝ) ≤ 1) 0).comp_affineMap
      ((A : E' →ₗ[ℝ] F').toAffineMap - AffineMap.const ℝ E' b)
  rw [preimage_univ] at h
  refine h.congr fun x _ ↦ ?_
  simp only [Function.comp_apply, FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    ContinuousLinearMap.coe_coe, AffineMap.const_apply]
  ring

/-- A least-squares objective is smooth with constant the square of the operator norm.
Neither the domain nor the codomain needs to be complete. -/
theorem lipschitzSmoothWith_leastSquares {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (A : E' →L[ℝ] F) (b : F) :
    LipschitzSmoothWith ℝ (‖A‖₊ ^ 2) (fun x ↦ ‖A x - b‖ ^ 2 / 2) := by
  have hd (x : E') := ((((A.hasFDerivAt (x := x)).sub_const b).norm_sq).mul_const (2⁻¹ : ℝ))
  simp only [← div_eq_mul_inv] at hd
  refine ⟨fun x ↦ (hd x).differentiableAt, fun x y ↦ ?_⟩
  have he : A y - b = (A x - b) + A (y - x) := by
    rw [map_sub]
    abel
  have hr : ‖A y - b‖ ^ 2 / 2 - ‖A x - b‖ ^ 2 / 2 -
      fderiv ℝ (fun x ↦ ‖A x - b‖ ^ 2 / 2) x (y - x) = ‖A (y - x)‖ ^ 2 / 2 := by
    rw [(hd x).fderiv, he, norm_add_sq_real]
    simp only [smul_apply, comp_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hr, Real.norm_of_nonneg (by positivity), dist_eq_norm, norm_sub_rev x y,
    NNReal.coe_pow, coe_nnNorm]
  have h := A.le_opNorm (y - x)
  calc
    ‖A (y - x)‖ ^ 2 / 2 ≤ (‖A‖ * ‖y - x‖) ^ 2 / 2 := by gcongr
    _ = ‖A‖ ^ 2 / 2 * ‖y - x‖ ^ 2 := by ring

end ContinuousLinearMap

namespace TauCeti

/-- The nonnegative multiple of the coordinatewise ℓ¹ norm is a closed proper convex
extended-real function. -/
theorem closedProperConvex_mul_sum_abs {ι : Type*} [Fintype ι] {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ClosedProperConvex (fun x : EuclideanSpace ℝ ι ↦ ((lam * ∑ j, |x j| : ℝ) : EReal)) := by
  have hc := (EuclideanSpace.convexOn_restrictedL1Norm (ι := ι) Finset.univ).smul hlam
  have hcont := (EuclideanSpace.continuous_restrictedL1Norm (ι := ι) Finset.univ).const_mul lam
  simpa only [Pi.smul_apply, smul_eq_mul, EuclideanSpace.restrictedL1Norm_def] using
    hc.closedProperConvex_coe hcont.lowerSemicontinuous

/-- For the lasso, FISTA with step size η and η ‖A‖² ≤ 1 attains the accelerated
least-squares objective bound against any competitor point. -/
theorem fista_leastSquares_l1_rate {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) {lam η : ℝ}
    (hlam : 0 ≤ lam) (hη : 0 < η) (hηK : η * ‖A‖ ^ 2 ≤ 1)
    (x₀ u : EuclideanSpace ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    let f := fun x : EuclideanSpace ℝ ι ↦ ‖A x - b‖ ^ 2 / 2
    let g := fun x : EuclideanSpace ℝ ι ↦ lam * ∑ j, |x j|
    let xk := (fista (prox (fun x ↦ (g x : EReal)) η ∘ gradientStep f η) x₀ k).1
    f xk + g xk ≤ f u + g u + 2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2) := by
  dsimp only
  have h := (A.convexOn_leastSquares b).fista_rate (A.lipschitzSmoothWith_leastSquares b)
    (closedProperConvex_mul_sum_abs hlam) hη (by simpa only [NNReal.coe_pow, coe_nnNorm] using hηK)
    x₀ u hk
  simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using h

end TauCeti
