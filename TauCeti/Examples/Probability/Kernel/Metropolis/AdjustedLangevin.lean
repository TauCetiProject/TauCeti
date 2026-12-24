/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Metropolis.AdjustedLangevin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Examples: the Metropolis-adjusted Langevin algorithm on the line

All examples use the drift `g x = x` on `ℝ`.

* With step size `1` the proposal is the centred normal law of variance `2` from every point. For
  the potential `x² / 2` the acceptance probability is `min 1 (exp ((x² - y²) / 4))`.
* With step size `1` and the potential `0`, for which `g` is not the gradient, the accepted flux
  from `x` to `y` is `min (exp (-y² / 4)) (exp (-x² / 4))`, which is symmetric.
* With step size `-1` and the potential `0` the chain moves from `x` to `2 x`. It is not reversible:
  the hypothesis `0 ≤ h` of `TauCeti.isReversible_malaKernel` cannot be dropped.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti.Examples.MetropolisAdjustedLangevin

/-- With drift `x` and step size `1` the proposal is the centred normal law of variance `2`. -/
theorem ulaKernel_id_one (x : ℝ) : ulaKernel (fun x : ℝ ↦ x) 1 x = gaussianReal 0 2 := by
  have h : (fun ξ : ℝ ↦ x - (1 : ℝ) • x + √(2 * 1) • ξ) = (√2 * ·) := by
    ext ξ
    simp
  rw [ulaKernel_apply measurable_id', h, Probability.map_const_mul_stdGaussian_real]
  congr 1
  ext
  simp

/-- For the standard normal target the acceptance probability is `min 1 (exp ((x² - y²) / 4))`. -/
theorem acceptance_sq (x y : ℝ) :
    metropolisHastingsAcceptance (fun x : ℝ ↦ ENNReal.ofReal (exp (-(x ^ 2 / 2))))
        (ulaDensity (fun x : ℝ ↦ x) 1) x y =
      ENNReal.ofReal (min 1 (exp ((x ^ 2 - y ^ 2) / 4))) := by
  simp only [metropolisHastingsAcceptance_def, ulaDensity_def, one_smul, sub_add_cancel,
    norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
    ← exp_add, ← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub, ENNReal.ofReal_min,
    ENNReal.ofReal_one]
  ring_nf

/-- For the potential `0` the accepted flux is `min (exp (-y² / 4)) (exp (-x² / 4))`, although the
proposal density `exp (-y² / 4)` is not symmetric. -/
theorem flux_zero (x y : ℝ) :
    ulaDensity (fun x : ℝ ↦ x) 1 x y *
        metropolisHastingsAcceptance (fun _ : ℝ ↦ 1) (ulaDensity (fun x : ℝ ↦ x) 1) x y =
      ENNReal.ofReal (min (exp (-y ^ 2 / 4)) (exp (-x ^ 2 / 4))) := by
  have h := mul_mul_metropolisHastingsAcceptance_eq_min (p := fun _ : ℝ ↦ 1)
    (q := ulaDensity (fun x : ℝ ↦ x) 1) (x := x) (y := y) (by simp [ulaDensity_def])
  simpa [ulaDensity_def, ENNReal.ofReal_min] using h

/-- With drift `x`, step size `-1` and potential `0` the chain moves from `x` to `2 x`. -/
theorem malaKernel_neg_one (x : ℝ) :
    malaKernel (fun _ : ℝ ↦ 0) (fun x : ℝ ↦ x) (-1) x = Measure.dirac (2 * x) := by
  have hula : ulaKernel (fun x : ℝ ↦ x) (-1) x = Measure.dirac (2 * x) := by
    have h : (fun ξ : ℝ ↦ x - (-1 : ℝ) • x + √(2 * -1) • ξ) = fun _ ↦ 2 * x := by
      ext ξ
      rw [sqrt_eq_zero_of_nonpos (by norm_num), smul_eq_mul, smul_eq_mul]
      ring
    rw [ulaKernel_apply measurable_id', h, Measure.map_const, measure_univ, one_smul]
  have ha : Measurable (Function.uncurry (metropolisHastingsAcceptance
      (fun _ : ℝ ↦ ENNReal.ofReal (exp (-0))) (ulaDensity (fun x : ℝ ↦ x) (-1)))) :=
    measurable_metropolisHastingsAcceptance measurable_const
      (measurable_ulaDensity measurable_id' _)
  have hone : metropolisHastingsAcceptance (fun _ : ℝ ↦ ENNReal.ofReal (exp (-0)))
      (ulaDensity (fun x : ℝ ↦ x) (-1)) x (2 * x) = 1 := by
    have h₁ : ulaDensity (fun x : ℝ ↦ x) (-1) x (2 * x) = 1 := by
      rw [ulaDensity_def, show 2 * x - x + (-1 : ℝ) • x = 0 by rw [smul_eq_mul]; ring]
      simp
    have h₂ : 1 ≤ ulaDensity (fun x : ℝ ↦ x) (-1) (2 * x) x := by
      rw [ulaDensity_def, ENNReal.one_le_ofReal, one_le_exp_iff]
      exact div_nonneg_of_nonpos (neg_nonpos.2 (sq_nonneg _)) (by norm_num)
    simpa [metropolisHastingsAcceptance_def, h₁] using h₂
  classical
  ext B hB
  rw [malaKernel_def, Kernel.metropolisHastings_apply_of_measurable _ ha x hB, hula,
    lintegral_dirac' _ ha.of_uncurry_left, hone, setLIntegral_dirac' ha.of_uncurry_left hB, hone,
    Measure.dirac_apply' _ hB]
  simp [Set.indicator_apply]

/-- With a negative step size the kernel need not be reversible. -/
theorem not_isReversible_malaKernel_neg_one :
    ¬ (malaKernel (fun _ : ℝ ↦ 0) (fun x : ℝ ↦ x) (-1)).IsReversible
      (targetMeasure fun _ : ℝ ↦ 0) := by
  intro h
  -- The chain moves all of `[1, 2]` into `[2, 4]`, and nothing of `[2, 4]` into `[1, 2)`.
  have h := h (measurableSet_Ico (a := (1 : ℝ)) (b := 2))
    (measurableSet_Icc (a := (2 : ℝ)) (b := 4))
  have h₁ : ∀ x ∈ Ico (1 : ℝ) 2,
      malaKernel (fun _ : ℝ ↦ 0) (fun x : ℝ ↦ x) (-1) x (Icc 2 4) = 1 := fun x hx ↦ by
    rw [malaKernel_neg_one, Measure.dirac_apply' _ measurableSet_Icc]
    exact indicator_of_mem (mem_Icc.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) 1
  have h₂ : ∀ x ∈ Icc (2 : ℝ) 4,
      malaKernel (fun _ : ℝ ↦ 0) (fun x : ℝ ↦ x) (-1) x (Ico 1 2) = 0 := fun x hx ↦ by
    rw [malaKernel_neg_one, Measure.dirac_apply' _ measurableSet_Ico]
    exact indicator_of_notMem (fun hx' ↦ by linarith [hx.1, hx'.2]) 1
  rw [setLIntegral_congr_fun measurableSet_Ico h₁, setLIntegral_congr_fun measurableSet_Icc h₂] at h
  norm_num [targetMeasure_def] at h

end TauCeti.Examples.MetropolisAdjustedLangevin
