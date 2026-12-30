/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.MeasureTheory.Integral.Selberg.Exponential
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Hermite beta Selberg normalization constant

For `c > 0` and `β ≥ 0`, the Mehta–Selberg formula evaluates the integral of the weight
`∏_{i<j} |xᵢ - xⱼ| ^ β * exp (-(c / 2) * ∑ᵢ xᵢ²)` on `Fin n → ℝ` as an explicit Gamma product. The
Lean definition of that product accepts arbitrary real inputs `β` and `c`. This file proves the
formula, from the Mehta integral `TauCeti.integral_mehta`, and identifies the partition function of
the Hermite beta ensemble with the constant at `c = β * n / 2`, for every `β ≥ 0` and every number
`n` of particles. More generally, it gives the partition function of the beta ensemble with the
one-particle weight `exp (-(r / 2) t²)` for `β ≥ 0` and `r > 0`. For `r ≤ 0` this ensemble is zero.

## Main results

* `TauCeti.Probability.hermiteBetaSelbergConst`: the explicit Mehta–Selberg formula.
* `TauCeti.Probability.integral_exp_mul_prod_abs_sub_rpow_eq_hermiteBetaSelbergConst`: **the
  Mehta–Selberg integral**.
* `TauCeti.Probability.hermiteBetaPartition_eq_hermiteBetaSelbergConst`: the partition function of
  the Hermite beta ensemble, for every `β ≥ 0` and every particle count.
* `TauCeti.Probability.hermiteBetaPartition_one_eq_hermiteBetaSelbergConst`: the one-particle
  identity, for every real `β`.
* `TauCeti.Probability.oneBodyBetaPartition_gaussian`,
  `TauCeti.Probability.isProbabilityMeasure_oneBodyBetaEnsemble_gaussian`,
  `TauCeti.Probability.oneBodyBetaEnsemble_gaussian_of_nonpos`: the partition function of the
  ensemble with a Gaussian one-particle weight, its normalization for `r > 0` and its vanishing for
  `r ≤ 0`.
* `TauCeti.Probability.oneBodyBetaEnsemble_zero_gaussian`: for `β = 0` its particles are independent
  Gaussian variables.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press, 2010, section 4.7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

namespace Probability

/-! ### Normalization constant -/

/-- The explicit Gamma-product expression for the classical Mehta–Selberg normalizing constant
for the weight `∏_{i<j} |xᵢ - xⱼ| ^ β * exp (-(c / 2) * ∑ᵢ xᵢ²)`.
For `c > 0` and `β ≥ 0`, the integral of this weight is this constant
(`TauCeti.Probability.integral_exp_mul_prod_abs_sub_rpow_eq_hermiteBetaSelbergConst`). The Lean
definition accepts arbitrary real `β` and `c`:
`c ^ (-(n / 2 + β * n * (n - 1) / 4)) * (2 * π) ^ (n / 2) *
  ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + j * β / 2) / Real.Gamma (1 + β / 2))`.
At the Hermite ensemble scaling `c = β * n / 2` it is the partition function
`TauCeti.Probability.hermiteBetaPartition β n`; see
`TauCeti.Probability.hermiteBetaPartition_eq_hermiteBetaSelbergConst`. -/
def hermiteBetaSelbergConst (β c : ℝ) (n : ℕ) : ℝ :=
  c ^ (-((n : ℝ) / 2 + β * n * ((n : ℝ) - 1) / 4)) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
    ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2))

/-- Defining formula for `TauCeti.Probability.hermiteBetaSelbergConst`. -/
theorem hermiteBetaSelbergConst_def (β c : ℝ) (n : ℕ) :
    hermiteBetaSelbergConst β c n =
      c ^ (-((n : ℝ) / 2 + β * n * ((n : ℝ) - 1) / 4)) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
        ∏ j ∈ Finset.Icc 1 n,
          (Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2)) := by
  unfold hermiteBetaSelbergConst
  rfl

/-- The Mehta–Selberg constant is strictly positive for `0 ≤ β` and `c > 0`. -/
theorem hermiteBetaSelbergConst_pos {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) (n : ℕ) :
    0 < hermiteBetaSelbergConst β c n := by
  unfold hermiteBetaSelbergConst
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos (by positivity) _))
    (Finset.prod_pos fun j _ => div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity)))

/-- At `n = 0`, the Mehta–Selberg constant is `1`. -/
@[simp]
theorem hermiteBetaSelbergConst_zero (β c : ℝ) : hermiteBetaSelbergConst β c 0 = 1 := by
  simp [hermiteBetaSelbergConst]

/-- At `n = 1`, the Mehta–Selberg constant is `√(2 * π / c)` when `β > -2`. -/
@[simp]
theorem hermiteBetaSelbergConst_one {β c : ℝ} (hβ : -2 < β) :
    hermiteBetaSelbergConst β c 1 = Real.sqrt (2 * Real.pi / c) := by
  have hG : Real.Gamma (1 + β / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold hermiteBetaSelbergConst
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero, Finset.Icc_self,
    Finset.prod_singleton, one_mul, div_self hG, mul_one]
  by_cases hc : 0 ≤ c
  · rw [Real.rpow_neg hc, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hc, one_div]
    ring
  · have hcneg : c < 0 := lt_of_not_ge hc
    rw [Real.rpow_def_of_neg hcneg, Real.sqrt_eq_zero'.2
      (div_nonpos_of_nonneg_of_nonpos (by positivity) hcneg.le)]
    have hcos : Real.cos (-(1 / 2) * Real.pi) = 0 :=
      Real.cos_eq_zero_iff.mpr ⟨-1, by ring⟩
    rw [hcos]
    ring

/-- **The Mehta–Selberg integral.** For `β ≥ 0` and `c > 0` the integral over `ℝⁿ` of
`exp (-(c / 2) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β` is the constant
`TauCeti.Probability.hermiteBetaSelbergConst β c n`. -/
theorem integral_exp_mul_prod_abs_sub_rpow_eq_hermiteBetaSelbergConst {β c : ℝ} (hβ : 0 ≤ β)
    (hc : 0 < c) (n : ℕ) :
    ∫ x : Fin n → ℝ, Real.exp (-(c / 2) * ∑ i, x i ^ 2) *
        ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β = hermiteBetaSelbergConst β c n := by
  have h := integral_mehta hc (div_nonneg hβ zero_le_two) n
  rw [mul_div_cancel₀ β two_ne_zero] at h
  simp only [← abs_det_vandermonde_rpow_eq_prod, neg_mul]
  have hprod := Finset.prod_Ico_add'
    (fun j : ℕ ↦ Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2)) 0 n 1
  rw [zero_add, Finset.Ico_add_one_right_eq_Icc, ← Finset.range_eq_Ico] at hprod
  rw [h, hermiteBetaSelbergConst_def, ← hprod]
  congr 1
  · congr 2
    ring
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_add_one, mul_div_assoc]

/-- **The partition function of the Hermite beta ensemble**: for every `β ≥ 0` and every number
`n` of particles it is the Mehta–Selberg constant with `c = β n / 2`. For `β = 0` and `n ≠ 0` both
sides vanish. -/
theorem hermiteBetaPartition_eq_hermiteBetaSelbergConst {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    hermiteBetaPartition β n = hermiteBetaSelbergConst β (β * n / 2) n := by
  rw [hermiteBetaPartition_def]
  simp only [hermiteBetaWeight_def]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [volume_pi, Measure.real]
  have hn' : (0 : ℝ) < n := mod_cast hn
  rcases hβ.eq_or_lt with rfl | hβ
  · have : NeZero n := ⟨hn.ne'⟩
    simp [hermiteBetaSelbergConst_def, Real.zero_rpow, hn'.ne', Measure.real]
  · rw [← integral_exp_mul_prod_abs_sub_rpow_eq_hermiteBetaSelbergConst hβ.le (by positivity)]
    simp only [show β * n / 2 / 2 = β * n / 4 by ring]

/-! ### Gaussian one-particle weights -/

/-- For `β ≥ 0` and `r > 0`, the partition function of the beta ensemble with the Gaussian
one-particle weight `exp (-(r / 2) t²)` is the Mehta–Selberg constant. -/
theorem oneBodyBetaPartition_gaussian {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (n : ℕ) :
    oneBodyBetaPartition β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n =
      hermiteBetaSelbergConst β r n := by
  rw [← integral_exp_mul_prod_abs_sub_rpow_eq_hermiteBetaSelbergConst hβ hr,
    oneBodyBetaPartition_def]
  simp only [oneBodyBetaWeight_gaussian, abs_det_vandermonde_rpow_eq_prod]

/-- For `β ≥ 0` and `r > 0`, the beta ensemble with the Gaussian one-particle weight
`exp (-(r / 2) t²)` is a probability measure. -/
theorem isProbabilityMeasure_oneBodyBetaEnsemble_gaussian {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r)
    (n : ℕ) :
    IsProbabilityMeasure (oneBodyBetaEnsemble β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n) :=
  isProbabilityMeasure_oneBodyBetaEnsemble (fun _ ↦ (Real.exp_pos _).le)
    ((hermiteBetaSelbergConst_pos hβ hr n).trans_eq (oneBodyBetaPartition_gaussian hβ hr n).symm)

/-- For `β ≥ 0` and `r ≤ 0`, the beta ensemble of `n + 1` particles with the one-particle weight
`exp (-(r / 2) t²)` is zero: its weight is not integrable, since the integrals with `c > 0` in place
of `r` are unbounded as `c → 0`. -/
theorem oneBodyBetaEnsemble_gaussian_of_nonpos {β r : ℝ} (hβ : 0 ≤ β) (hr : r ≤ 0) (n : ℕ) :
    oneBodyBetaEnsemble β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1) = 0 := by
  have hint : ¬Integrable (oneBodyBetaWeight β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1)) := by
    intro h
    -- The Selberg constants are bounded by the integral of the weight.
    have hle (c : ℝ) (hc : 0 < c) : hermiteBetaSelbergConst β c (n + 1) ≤
        ∫ x, oneBodyBetaWeight β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1) x := by
      rw [← oneBodyBetaPartition_gaussian hβ hc, oneBodyBetaPartition_def]
      refine integral_mono_of_nonneg
        (.of_forall (oneBodyBetaWeight_nonneg fun _ ↦ (Real.exp_pos _).le)) h
          (.of_forall fun x ↦ ?_)
      simp only [oneBodyBetaWeight_gaussian]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (abs_nonneg _) _)
      exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hexp : -(((n + 1 : ℕ) : ℝ) / 2 + β * (n + 1 : ℕ) * (((n + 1 : ℕ) : ℝ) - 1) / 4) < 0 := by
      push_cast
      rw [add_sub_cancel_right]
      have : 0 ≤ β * (n + 1) * n / 4 := by positivity
      have : (0 : ℝ) < (n + 1) / 2 := by positivity
      linarith
    have htop := (tendsto_rpow_neg_nhdsGT_zero hexp).atTop_mul_const
      (hermiteBetaSelbergConst_pos hβ one_pos (n + 1))
    obtain ⟨c, hc, hc₀⟩ := ((htop.eventually_gt_atTop
      (∫ x, oneBodyBetaWeight β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1) x)).and
        self_mem_nhdsWithin).exists
    refine absurd (hle c hc₀) (not_le.2 (hc.trans_eq ?_))
    simp only [hermiteBetaSelbergConst_def, Real.one_rpow, one_mul, mul_assoc]
  rw [oneBodyBetaEnsemble_def, oneBodyBetaPartition_def, integral_undef hint]
  simp

/-- Without interaction, that is for `β = 0`, the particles of the beta ensemble with the
one-particle weight `exp (-(r / 2) t²)`, `r > 0`, are independent Gaussian variables of variance
`1 / r`. -/
theorem oneBodyBetaEnsemble_zero_gaussian {r : ℝ} (hr : 0 < r) (n : ℕ) :
    oneBodyBetaEnsemble 0 (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n =
      Measure.pi fun _ ↦ gaussianReal 0 r⁻¹.toNNReal := by
  have hv : r⁻¹.toNNReal ≠ 0 := by simpa using hr
  have hZ : ∫ t : ℝ, Real.exp (-(r / 2) * t ^ 2) = √(2 * Real.pi * r⁻¹) := by
    rw [integral_gaussian]
    congr 1
    field_simp
  rw [pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ ↦ hv, ← volume_pi,
    oneBodyBetaEnsemble_def, oneBodyBetaPartition_def]
  simp only [oneBodyBetaWeight_def, Real.rpow_zero, mul_one]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-(r / 2) * t ^ 2)), hZ]
  refine congrArg _ (funext fun x ↦ ?_)
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _]
  simp only [gaussianPDFReal, Real.coe_toNNReal _ (inv_pos.2 hr).le, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, inv_pow]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
  field_simp
  ring

/-- For every real `β`, the one-particle partition function equals the explicit Gamma-product
expression at `c = β / 2`. For `β > 0`, this is the classical one-particle normalization. -/
theorem hermiteBetaPartition_one_eq_hermiteBetaSelbergConst (β : ℝ) :
    hermiteBetaPartition β 1 = hermiteBetaSelbergConst β (β / 2) 1 := by
  by_cases hβ : 0 < β
  · rw [hermiteBetaPartition_one, hermiteBetaSelbergConst_one (by linarith : -2 < β)]
    congr 1
    ring
  · have hβ' : β ≤ 0 := le_of_not_gt hβ
    have hpow : (β / 2) ^ (-2⁻¹ : ℝ) = 0 := by
      rw [show (-2⁻¹ : ℝ) = -1 / 2 by norm_num, ← Real.inv_sqrt_eq_rpow,
        Real.sqrt_eq_zero'.2 (by linarith), inv_zero]
    rw [hermiteBetaPartition_one, Real.sqrt_eq_zero'.2
      (div_nonpos_of_nonneg_of_nonpos (by positivity) hβ')]
    simp [hermiteBetaSelbergConst, hpow]

end Probability

end TauCeti
