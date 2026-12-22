/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Analytic.ExponentialIntegral

/-!
# Taylor coefficients of the Fock Gaussian integral along a line

Restrict the positive-sign Fock kernel to a complex line. The integral against an essentially
bounded measurable function has infinite Taylor radius, and its derivatives at zero are pairings
against polynomial vectors. Taking the direction to be `c • v` incorporates a scale `c`
into the line `t ↦ t • v` without a separate rescaling lemma.

This is the differentiation underlying `New.Space.iteratedDeriv_integral_exp_mul_realVac`
in `New/Derivatives/Vacuum/TightFrames.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(`72fead1`).
-/

public section

open MeasureTheory MvPolynomial
open scoped ComplexConjugate NNReal

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι]

/-- Along a line in direction `v`, the coefficient of degree `n` of the Gaussian integral
is the pairing against the Fock vector of `(∑ i, v i • X i)^n`, divided by `n!`. -/
theorem hasFPowerSeriesOnBall_integral_cexp_gaussian [DecidableEq ι] (v : ι → ℂ)
    {f : (ι → ℂ) → ℂ} (hf : MemLp f ⊤ (measure ι)) :
    HasFPowerSeriesOnBall
      (fun z : ℂ ↦ ∫ w, Complex.exp (z * ∑ i, v i * conj (w i)) * gaussian ι w * f w ∂measure ι)
      (.ofScalars ℂ fun n ↦ (∫ w, polyVector 1 ((∑ i, C (v i) * X i) ^ n) w * f w ∂measure ι) /
        n.factorial) 0 ⊤ := by
  have hsup : eLpNormEssSup f (measure ι) < ⊤ := by
    simpa only [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_lt_top
  obtain ⟨M, hM⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hsup
  let L (w : ι → ℂ) : ℂ := ∑ i, v i * conj (w i)
  let C₀ : ℝ := ∑ i, ‖v i‖
  have hL : Continuous L := by
    dsimp only [L]
    fun_prop
  have hLnorm (w : ι → ℂ) : ‖L w‖ ≤ C₀ * ‖w‖ := by
    calc
      ‖L w‖ ≤ ∑ i, ‖v i * conj (w i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖v i‖ * ‖w‖ := by
        simp only [norm_mul, Complex.norm_conj]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (norm_nonneg _)
      _ = C₀ * ‖w‖ := (Finset.sum_mul ..).symm
  have hcoeff (n : ℕ) (w : ι → ℂ) :
      L w ^ n / n.factorial * (gaussian ι w * f w) =
        (polyVector 1 ((∑ i, C (v i) * X i) ^ n) w * f w) / n.factorial := by
    rw [polyVector_apply, map_pow, map_sum]
    simp only [map_mul, eval_C, eval_X, holomorphicCoord_apply, Pi.one_apply, ite_true, L]
    ring
  have hseries (r : ℝ≥0) (hr : 0 < r) :
      HasFPowerSeriesOnBall (fun z : ℂ ↦ ∫ w, Complex.exp (z * L w) * gaussian ι w * f w ∂measure ι)
        (.ofScalars ℂ fun n ↦ (∫ w, polyVector 1 ((∑ i, C (v i) * X i) ^ n) w * f w ∂measure ι) /
          n.factorial) 0 r := by
    have hint : Integrable
        (fun w ↦ (Real.exp ((r : ℝ) * ‖L w‖) : ℂ) * (gaussian ι w * f w)) (measure ι) := by
      have hc : Continuous fun w ↦ (Real.exp ((r : ℝ) * ‖L w‖) : ℂ) * gaussian ι w :=
        by fun_prop
      refine ((integrable_exp_mul_norm_gaussian ((r : ℝ) * C₀)).mul_const (M : ℝ)).mono'
        ((hc.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr
          (.of_forall fun w ↦ mul_assoc _ _ _)) ?_
      filter_upwards [hM] with w hw
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [← mul_assoc, mul_assoc (r : ℝ)]
      gcongr
      · exact hLnorm w
      · exact_mod_cast hw
    simpa only [← mul_assoc (Complex.exp _) (gaussian ι _), hcoeff, integral_div] using
      hasFPowerSeriesOnBall_integral_cexp_mul hL.aestronglyMeasurable hr hint
  refine ⟨ENNReal.eq_top_of_forall_nnreal_le (fun r ↦ ?_) |>.ge, by simp, ?_⟩
  · exact (ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)).trans
      (hseries (r + 1) (by positivity)).r_le
  · intro z _
    apply (hseries (‖z‖₊ + 1) (by positivity)).hasSum
    simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using
      ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right ‖z‖₊ (by norm_num : (0 : ℝ≥0) < 1))

/-- The derivative of order `n` at zero of the Gaussian line integral is its pairing against
the polynomial Fock vector of the `n`-th power of the line's linear form. -/
theorem iteratedDeriv_integral_cexp_gaussian_zero [DecidableEq ι] (v : ι → ℂ)
    {f : (ι → ℂ) → ℂ} (hf : MemLp f ⊤ (measure ι)) (n : ℕ) :
    iteratedDeriv n
        (fun z : ℂ ↦ ∫ w, Complex.exp (z * ∑ i, v i * conj (w i)) * gaussian ι w * f w
          ∂measure ι) 0 =
      ∫ w, polyVector 1 ((∑ i, C (v i) * X i) ^ n) w * f w ∂measure ι := by
  have h := (hasFPowerSeriesOnBall_integral_cexp_gaussian v hf).hasFPowerSeriesAt
  have heq := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) heq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hn
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hn

end TauCeti.Fock
