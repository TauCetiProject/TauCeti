/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.RandomPolynomial.FubiniStudy
import TauCeti.Analysis.SpecialFunctions.Log.Bilinear

/-!
# The Fubini–Study metric from the covariance kernel

For a Gaussian linear combination with coefficient covariance `S` and functions `φ i`, write
`K(x, y) = (φ · x) ⬝ᵥ S *ᵥ (φ · y)`. At positive variance the mixed Hessian of `log K`
on the diagonal gives `Matrix.fubiniStudyPullback`. In one variable the square root of the
mixed derivative divided by `π` gives `Matrix.zeroIntensity`. These identities let one compute
the metric and intensity from a closed form for the kernel without differentiating each
basis function separately.

See A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
Bull. Amer. Math. Soc. (N.S.) 32 (1995), §4.4 and Theorems 3.1 and 7.1.
-/

public section

open Real

namespace Matrix

variable {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}

/-- The entries of the Fubini–Study pull-back are the mixed partial derivatives of the
logarithm of the kernel on the diagonal. Only differentiability at the given point is needed. -/
theorem IsSymm.fubiniStudyPullback_apply_eq_fderiv_fderiv_log
    {κ : Type*} [Finite κ] [DecidableEq κ] (hS : S.IsSymm)
    {φ : ι → EuclideanSpace ℝ κ → ℝ} {t : EuclideanSpace ℝ κ}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) t) (hq : (φ · t) ⬝ᵥ S *ᵥ (φ · t) ≠ 0) (j k : κ) :
    S.fubiniStudyPullback φ t j k =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ log ((φ · x) ⬝ᵥ S *ᵥ (φ · y))) t
        (EuclideanSpace.single k 1)) t (EuclideanSpace.single j 1) := by
  have := Fintype.ofFinite κ
  rw [hS.fderiv_fderiv_log_dotProduct_mulVec hφ hq, fubiniStudyPullback_apply]

/-- In one variable the Edelman–Kostlan intensity is `1 / π` times the square root of
the mixed derivative of the logarithm of the kernel at a point of positive variance. -/
theorem IsSymm.zeroIntensity_eq_sqrt_deriv_deriv_log_div_pi (hS : S.IsSymm)
    {φ : ι → ℝ → ℝ} {t : ℝ} (hφ : ∀ i, DifferentiableAt ℝ (φ i) t)
    (hq : 0 < (φ · t) ⬝ᵥ S *ᵥ (φ · t)) :
    S.zeroIntensity φ t =
      √(deriv (fun x ↦ deriv (fun y ↦ log ((φ · x) ⬝ᵥ S *ᵥ (φ · y))) t) t) / π := by
  have h := hS.fderiv_fderiv_log_dotProduct_mulVec hφ hq.ne' 1 1
  simp only [fderiv_apply_one_eq_deriv, ← sq, ← zeroGram_def] at h
  rw [h, sqrt_div' _ (sq_nonneg _), sqrt_sq hq.le, zeroIntensity_def]
  ring

end Matrix
