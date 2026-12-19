/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.MeasureTheory.Function.Lp.SequenceValued.Integral
public import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum

/-!
# Integrals of real square sums

The general finite-exponent integration formulas specialize to squares of the coordinates
of real `ℓ²`-valued functions. The integrated square sum controls assembly of square-integrable
sequences and equals the integral of the squared sequence norm.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal lp

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set ι}

/-- The square-sum specialization of countably supported Tonelli. -/
theorem lintegral_squareSum {a : α → ι → ℝ} (hs : s.Countable)
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ) :
    (∫⁻ t, squareSum (a t) ∂μ) = ∑' i, ∫⁻ t, ENNReal.ofReal (a t i ^ 2) ∂μ := by
  simp only [squareSum_def]
  exact lintegral_tsum_of_ae_support hs (hsupp.mono fun t ht i hi ↦ by simp [ht i hi])
    fun i ↦ ((ha i).aemeasurable.pow_const 2).ennreal_ofReal

/-- Finite integrated square sums imply almost everywhere square summability. -/
theorem ae_memℓp_of_lintegral_squareSum_lt_top {a : α → ι → ℝ} (hs : s.Countable)
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ)
    (henergy : (∫⁻ t, squareSum (a t) ∂μ) < ∞) : ∀ᵐ t ∂μ, Memℓp (a t) 2 := by
  apply ae_memℓp_of_lintegral_tsum_enorm_rpow_lt_top (by norm_num) hs hsupp ha
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_sq_eq_ofReal_sq,
    squareSum_def] using henergy

/-- Assembling square-summable coefficients with finite integrated square sum gives `MemLp`. -/
theorem memLp_ofCoeffs_two {a : α → ι → ℝ} (hs : s.Countable)
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ)
    (henergy : (∫⁻ t, squareSum (a t) ∂μ) < ∞) : MemLp (fun t ↦ lp.ofCoeffs 2 (a t)) 2 μ := by
  apply memLp_ofCoeffs (by norm_num) hs hsupp ha
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_sq_eq_ofReal_sq,
    squareSum_def] using henergy

/-- The integrated squared norm of decoded coefficients is their real integrated square sum. -/
theorem integral_sq_norm_ofCoeffs {a : α → ι → ℝ} (hs : s.Countable)
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ)
    (henergy : (∫⁻ t, squareSum (a t) ∂μ) < ∞) :
    (∫ t, ‖lp.ofCoeffs 2 (a t)‖ ^ 2 ∂μ) = (∫⁻ t, squareSum (a t) ∂μ).toReal := by
  have h := integral_norm_rpow_ofCoeffs (p := 2) (by norm_num) hs hsupp ha
    (by simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_sq_eq_ofReal_sq,
      squareSum_def] using henergy)
  simp_rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_sq_eq_ofReal_sq] at h
  simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast,
    squareSum_def] using h

end TauCeti

namespace MeasureTheory

open TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℓ²(ι, ℝ)}

/-- The extended integral of squared coordinate values sums to the extended norm integral. -/
theorem AEStronglyMeasurable.tsum_lintegral_ofReal_sq_eval (hF : AEStronglyMeasurable F μ) :
    (∑' i, ∫⁻ t, ENNReal.ofReal (F t i ^ 2) ∂μ) = ∫⁻ t, ENNReal.ofReal (‖F t‖ ^ 2) ∂μ := by
  have h := hF.tsum_lintegral_enorm_rpow_eval (by norm_num)
  simp_rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_sq_eq_ofReal_sq] at h
  simpa [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg] using h

/-- The squared-coordinate integrals form a summable real family. -/
theorem MemLp.summable_integral_sq_eval (hF : MemLp F 2 μ) :
    Summable (fun i ↦ ∫ t, F t i ^ 2 ∂μ) := by
  simpa [Real.norm_eq_abs, sq_abs] using hF.summable_integral_norm_rpow_eval (by norm_num)

/-- The integral of the squared norm equals the sum of squared-coordinate integrals. -/
theorem MemLp.tsum_integral_sq_eval (hF : MemLp F 2 μ) :
    (∑' i, ∫ t, F t i ^ 2 ∂μ) = ∫ t, ‖F t‖ ^ 2 ∂μ := by
  simpa [Real.norm_eq_abs, sq_abs] using hF.tsum_integral_norm_rpow_eval (by norm_num)

end MeasureTheory
