/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments

/-!
# Weighted integrals controlled by the integrals over balls

If every closed ball of radius `r` carries `f`-mass at most `M`, then the integral of `f` against
a weight `φ` is at most `C M ∫⁻ ψ`, as soon as `φ x` is at most `C` times the `ψ`-mass of the
closed ball of radius `r` about `x`, for every `x`. This is Tonelli's theorem applied to
`(x, y) ↦ f x ψ y 1_{dist x y ≤ r}`.

On `ℂ`, the Gaussian `exp (-π |z|²)` is dominated in this way by `exp (-π |z|² / 2)`, whose
integral is `2`. Hence a Gaussian average of a function is at most `2 e^π / π` times the largest
integral of the function over a closed unit disc. Tao and Vu use this to reduce Gaussian averages
in their forward Littlewood–Offord theorem to integrals over unit discs.

## Main results

* `MeasureTheory.lintegral_mul_le_of_le_setLIntegral_closedBall`: the local-to-global bound
  `∫⁻ f φ ≤ C M ∫⁻ ψ`.
* `Complex.volume_closedBall_one`: a closed unit disc in `ℂ` has volume `π`.
* `Complex.lintegral_mul_ofReal_exp_neg_pi_mul_sq_norm_le`: on `ℂ`,
  `∫⁻ f(z) e^{-π |z|²} dz ≤ (2 e^π / π) M` when every closed unit disc carries `f`-mass at most
  `M`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, proof of Theorem 6.6 (covering `ℂ` by unit balls), https://arxiv.org/abs/0708.2895.
-/

public section

open Metric Set
open scoped ENNReal Real

namespace MeasureTheory

variable {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
  [OpensMeasurableSpace α]

/-- **Local-to-global bound for weighted integrals.** If every closed ball of radius `r` carries
`f`-mass at most `M`, and the weight `φ` is dominated at every point `x` by `C` times the
`ψ`-mass of the closed ball of radius `r` about `x`, then `∫⁻ f φ ≤ C M ∫⁻ ψ`. -/
theorem lintegral_mul_le_of_le_setLIntegral_closedBall (μ : Measure α) [SFinite μ]
    {f φ ψ : α → ℝ≥0∞} (hf : Measurable f) (hψ : Measurable ψ) {r : ℝ} {C M : ℝ≥0∞}
    (hφ : ∀ x, φ x ≤ C * ∫⁻ y in closedBall x r, ψ y ∂μ)
    (hM : ∀ y, ∫⁻ x in closedBall y r, f x ∂μ ≤ M) :
    ∫⁻ x, f x * φ x ∂μ ≤ C * M * ∫⁻ y, ψ y ∂μ := by
  -- Both iterated integrals of `F` are the integrals of `f` and `ψ` over balls.
  set F : α × α → ℝ≥0∞ := {p | dist p.1 p.2 ≤ r}.indicator fun p ↦ f p.1 * ψ p.2
  have hF : Measurable F := ((hf.comp measurable_fst).mul (hψ.comp measurable_snd)).indicator
    (measurableSet_le measurable_dist measurable_const)
  have h₁ (x : α) : f x * ∫⁻ y in closedBall x r, ψ y ∂μ = ∫⁻ y, F (x, y) ∂μ := by
    rw [← lintegral_const_mul _ hψ, ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y ↦ ?_
    by_cases h : dist x y ≤ r <;> simp [F, indicator, h, dist_comm y x]
  have h₂ (y : α) : ψ y * ∫⁻ x in closedBall y r, f x ∂μ = ∫⁻ x, F (x, y) ∂μ := by
    rw [← lintegral_const_mul _ hf, ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun x ↦ ?_
    by_cases h : dist x y ≤ r <;> simp [F, indicator, h, mul_comm (ψ y)]
  calc ∫⁻ x, f x * φ x ∂μ ≤ ∫⁻ x, C * (f x * ∫⁻ y in closedBall x r, ψ y ∂μ) ∂μ :=
        lintegral_mono fun x ↦ by
          rw [mul_left_comm]
          exact mul_le_mul_right (hφ x) _
    _ = C * ∫⁻ y, ∫⁻ x, F (x, y) ∂μ ∂μ := by
        simp_rw [h₁]
        rw [lintegral_const_mul _ hF.lintegral_prod_right',
          lintegral_lintegral_swap (f := fun x y ↦ F (x, y)) hF.aemeasurable]
    _ = C * ∫⁻ y, ψ y * ∫⁻ x in closedBall y r, f x ∂μ ∂μ := by simp_rw [h₂]
    _ ≤ C * ∫⁻ y, ψ y * M ∂μ := by gcongr with y; exact hM y
    _ = C * M * ∫⁻ y, ψ y ∂μ := by rw [lintegral_mul_const _ hψ]; ring

end MeasureTheory

namespace Complex

open MeasureTheory

/-- A closed unit disc in `ℂ` has volume `π`. -/
theorem volume_closedBall_one (z : ℂ) : volume (closedBall z 1) = ENNReal.ofReal π := by
  rw [Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi]

/-- **Gaussian averages on `ℂ` are controlled by integrals over unit discs.** If every closed unit
disc carries `f`-mass at most `M`, then `∫⁻ f(z) e^{-π |z|²} dz ≤ (2 e^π / π) M`. -/
theorem lintegral_mul_ofReal_exp_neg_pi_mul_sq_norm_le {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    {M : ℝ≥0∞} (hM : ∀ z, ∫⁻ w in closedBall z 1, f w ≤ M) :
    ∫⁻ z, f z * ENNReal.ofReal (rexp (-π * ‖z‖ ^ 2)) ≤ ENNReal.ofReal (2 * rexp π / π) * M := by
  set ψ : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (rexp (-(π / 2) * ‖w‖ ^ 2))
  have hψ : Measurable ψ := by fun_prop
  -- `∫ exp (-(π / 2) |w|²) dw = 2`.
  have hψint : ∫⁻ w, ψ w = ENNReal.ofReal 2 := by
    have hb : 0 < π / 2 := by positivity
    have hi : Integrable fun w : ℂ ↦ rexp (-(π / 2) * ‖w‖ ^ 2) := by
      simpa using TauCeti.integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (E := ℂ) hb 0
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ (Real.exp_pos _).le),
      GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_real_complex]
    norm_num [div_div_eq_mul_div, Real.pi_ne_zero]
  -- On the closed unit disc about `z`, `exp (-(π / 2) |w|²) ≥ e^{-π} exp (-π |z|²)`.
  have hφ (z : ℂ) : ENNReal.ofReal (rexp (-π * ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (rexp π / π) * ∫⁻ w in closedBall z 1, ψ w := by
    have hle : ∀ w ∈ closedBall z 1,
        ENNReal.ofReal (rexp (-π) * rexp (-π * ‖z‖ ^ 2)) ≤ ψ w := by
      intro w hw
      have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
        have := norm_le_norm_add_norm_sub' w z
        rw [mem_closedBall, dist_eq_norm] at hw
        linarith
      have hsq : ‖w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
        nlinarith [norm_nonneg w, norm_nonneg z, sq_nonneg (‖z‖ - 1)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]
    calc ENNReal.ofReal (rexp (-π * ‖z‖ ^ 2))
        = ENNReal.ofReal (rexp π / π) *
            (ENNReal.ofReal (rexp (-π) * rexp (-π * ‖z‖ ^ 2)) * ENNReal.ofReal π) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.exp_neg]
          field_simp
      _ ≤ ENNReal.ofReal (rexp π / π) * ∫⁻ w in closedBall z 1, ψ w := by
          gcongr
          calc ENNReal.ofReal (rexp (-π) * rexp (-π * ‖z‖ ^ 2)) * ENNReal.ofReal π
              = ∫⁻ _ in closedBall z 1, ENNReal.ofReal (rexp (-π) * rexp (-π * ‖z‖ ^ 2)) := by
                rw [setLIntegral_const, Complex.volume_closedBall_one]
            _ ≤ ∫⁻ w in closedBall z 1, ψ w := setLIntegral_mono hψ hle
  calc ∫⁻ z, f z * ENNReal.ofReal (rexp (-π * ‖z‖ ^ 2))
      ≤ ENNReal.ofReal (rexp π / π) * M * ∫⁻ w, ψ w :=
        lintegral_mul_le_of_le_setLIntegral_closedBall volume hf hψ hφ hM
    _ = ENNReal.ofReal (2 * rexp π / π) * M := by
        rw [hψint, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end Complex
