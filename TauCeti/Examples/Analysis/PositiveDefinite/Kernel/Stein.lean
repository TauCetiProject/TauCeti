/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.Stein.Discrepancy
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments

/-!
# Checks for kernel Stein discrepancies

The target is a multiple of the standard Gaussian law on `ℝᵈ`, with the density `c exp (-‖x‖² / 2)`
for any `c` (for `c ≤ 0` the target is `0`), and with the score `b x = -x`.

* **The Gaussian kernel.** Its mixed divergence is `(d / σ² - ‖x - y‖² / σ⁴) k(x, y)`
  (`kernelMixedDivergence_gaussianKernel`), so on the diagonal the Stein kernel is `‖x‖² + d / σ²`
  (`steinKernel_gaussianKernel_self`). The hypotheses of the main theorem hold: the squared kernel
  Stein discrepancy of a finite measure `μ` with a finite first moment is a squared maximum mean
  discrepancy (`ksdSq_gaussianKernel_eq_mmd_sq`). The left side does not contain the constant `c`.
* **The constant kernel.** The Stein kernel of `k = 1` is `⟪b x, b y⟫`, and the discrepancy is
  `‖∫ b dμ‖²`. So it vanishes for every measure with a finite first moment and mean `0`: the
  constant kernel does not separate laws
  (`ksdSq_one_neg_eq_zero`).
-/

public section

open Function MeasureTheory TauCeti
open scoped Gradient RealInnerProductSpace

namespace TauCeti.Examples.Stein

variable {d : ℕ}

/-- For the constant kernel and the score `-x` the discrepancy vanishes for every measure with a
finite first moment and mean `0`. -/
theorem ksdSq_one_neg_eq_zero {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : Integrable id μ)
    (h0 : ∫ x, x ∂μ = 0) : ksdSq (fun _ _ ↦ 1) (fun x ↦ -x) μ = 0 := by
  rw [ksdSq_one (b := fun x ↦ -x) hμ.neg, integral_neg, h0]
  simp

/-- The mixed divergence of the Gaussian kernel. -/
theorem kernelMixedDivergence_gaussianKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    kernelMixedDivergence (gaussianKernel σ) x y =
      (d / σ ^ 2 - ‖x - y‖ ^ 2 / σ ^ 4) * gaussianKernel σ x y := by
  set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have h (i) : fderiv ℝ (fun x' ↦ fderiv ℝ (gaussianKernel σ x') y (e i)) x (e i) =
      gaussianKernel σ x y * (σ ^ 2)⁻¹ * (1 - (σ ^ 2)⁻¹ * ⟪x - y, e i⟫ ^ 2) := by
    simp only [(hasFDerivAt_gaussianKernel_right σ _ y).fderiv, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    have h₂ : HasFDerivAt (fun x' ↦ ⟪x' - y, e i⟫) (innerSL ℝ (e i)) x := by
      have h := ((innerSL ℝ (e i)).hasFDerivAt (x := x)).sub_const (innerSL ℝ (e i) y)
      refine h.congr_of_eventuallyEq (.of_forall fun x' ↦ ?_)
      simp only [innerSL_apply_apply, ← inner_sub_right, real_inner_comm (e i)]
    rw [(((hasFDerivAt_gaussianKernel_left σ x y).mul_const (σ ^ 2)⁻¹).fun_mul h₂).fderiv]
    have hneg : ⟪y - x, e i⟫ = -⟪x - y, e i⟫ := by rw [← neg_sub, inner_neg_left]
    have hself : ⟪e i, e i⟫ = 1 := by simp
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hneg, hself]
    ring
  have hd : DifferentiableAt ℝ (fun x' ↦ ∇ (gaussianKernel σ x') y) x :=
    ((contDiff_gaussianKernel σ).gradient_slice_right_left (m := 1) le_rfl y).differentiable
      one_ne_zero x
  simp only [kernelMixedDivergence_eq_sum hd e, h, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  have hsum : ∑ i, ⟪x - y, e i⟫ ^ 2 = ‖x - y‖ ^ 2 := by
    simpa using e.sum_sq_norm_inner_left (x - y)
  rw [hsum]
  simp
  ring

/-- On the diagonal the Stein kernel of the Gaussian kernel, for the standard Gaussian law, is
`‖x‖ ^ 2 + d / σ ^ 2`. -/
theorem steinKernel_gaussianKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    steinKernel (gaussianKernel σ) (fun x ↦ -x) x x = ‖x‖ ^ 2 + d / σ ^ 2 := by
  have hleft : fderiv ℝ (fun x' ↦ gaussianKernel σ x' x) x = 0 := by
    simp [(hasFDerivAt_gaussianKernel_left σ x x).fderiv]
  simp [steinKernel_def, kernelMixedDivergence_gaussianKernel, hleft,
    (hasFDerivAt_gaussianKernel_right σ x x).fderiv]

/-- The density `c exp (-‖x‖² / 2)` has the score `-x`. -/
theorem hasGradientAt_const_mul_exp_neg_norm_sq (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun x ↦ c * Real.exp (-‖x‖ ^ 2 / 2)) ((c * Real.exp (-‖x‖ ^ 2 / 2)) • -x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h (x : EuclideanSpace ℝ (Fin d)) : -(1 / 2) * ‖x‖ ^ 2 = -‖x‖ ^ 2 / 2 := by ring
  have hd := (hasFDerivAt_exp_neg_mul_norm_sub_sq (1 / 2) 0 x).const_mul c
  simp only [sub_zero, h] at hd
  refine hd.congr_fderiv ?_
  ext v
  simp [mul_assoc]

/-- **The main theorem for the standard Gaussian law and the Gaussian kernel.** For every finite
measure `μ` with a finite first moment the squared kernel Stein discrepancy is the squared maximum
mean discrepancy of `μ` and the target for the Stein kernel. The target has the density
`c * exp (-‖x‖ ^ 2 / 2)`, for any constant `c`; it is `0` for `c ≤ 0`. -/
theorem ksdSq_gaussianKernel_eq_mmd_sq (σ : ℝ) (c : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    ksdSq (gaussianKernel σ) (fun x ↦ -x) μ =
      ((posSemidef_gaussianKernel σ).steinKernel (contDiff_gaussianKernel σ) fun x ↦ -x).mmd μ
        (volume.withDensity fun x ↦ ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2))) ^ 2 := by
  have h (x : EuclideanSpace ℝ (Fin d)) : -(1 / 2) * ‖x‖ ^ 2 = -‖x‖ ^ 2 / 2 := by ring
  refine (posSemidef_gaussianKernel σ).ksdSq_eq_mmd_sq (contDiff_gaussianKernel σ) (C := 1)
    (D := d / σ ^ 2) (fun x ↦ (gaussianKernel_self σ x).le)
    (fun x ↦ by simp [kernelMixedDivergence_gaussianKernel])
    (hasGradientAt_const_mul_exp_neg_norm_sq c) ?_ ?_ hμ.neg
  · simpa only [h, zero_mul, add_zero, mul_one] using integrable_mul_exp_neg_mul_sq_norm_mul_add
      (E := EuclideanSpace ℝ (Fin d)) one_half_pos c 1 0
  · refine (integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
    refine (integrable_mul_exp_neg_mul_sq_norm_mul_add (E := EuclideanSpace ℝ (Fin d))
      one_half_pos |c| 1 1).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [ENNReal.toReal_ofReal', norm_smul, norm_neg, h, Real.norm_of_nonneg (le_max_right _ _)]
    refine mul_le_mul ?_ (by nlinarith [sq_nonneg (‖x‖ - 1)]) (norm_nonneg x) (by positivity)
    refine max_le ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_nonneg _)

end TauCeti.Examples.Stein
