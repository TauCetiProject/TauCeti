/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.Basic
public import TauCeti.Probability.Distributions.Triangular.Uniform
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Power
import TauCeti.Probability.Distributions.Triangular.Moments

/-!
# Differential entropy of the triangular law

The triangular law on `(a, b)` with mode `c` has differential entropy `1/2 + log ((b - a) / 2)`,
whatever the mode (`TauCeti.Probability.differentialEntropy_triangularMeasure`). On each side of the
mode the density `p` is linear, with values between `0` and `M = 2 / (b - a)`, so the substitution
`u = p x` turns `∫ p log p` into a multiple of `∫ u in 0..M, u log u`; the two multiples add up to
the same total for every `c`.

The sum of two independent uniform variables on intervals of the same length `w` is triangular on an
interval of length `2 w`, so its entropy is `1/2 + log w`
(`TauCeti.Probability.differentialEntropy_uniformMeasure_conv_uniformMeasure`). Each summand has
entropy `log w`: the independent summand raises the entropy by exactly `1/2`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {a b c d : ℝ}

/-- The entropy integrand of a triangular density is integrable, for all parameter values. -/
private theorem integrable_triangularPDFReal_mul_log (a b c : ℝ) :
    Integrable fun x ↦ triangularPDFReal a b c x * Real.log (triangularPDFReal a b c x) := by
  have hm := measurable_triangularPDFReal a b c
  rcases lt_or_ge a b with hab | hba
  swap
  · simp [triangularPDFReal_of_notMem_Ioo, Ioo_eq_empty_of_le hba]
  -- The density takes values in `[0, 2 / (b - a)]`, on which `u log u` is bounded.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 / (b - a)))
    Real.continuous_mul_log.continuousOn
  have hon : IntegrableOn
      (fun x ↦ triangularPDFReal a b c x * Real.log (triangularPDFReal a b c x)) (Ioo a b) :=
    .of_bound measure_Ioo_lt_top (hm.mul hm.log).aestronglyMeasurable C
      (.of_forall fun x ↦ hC _ ⟨triangularPDFReal_nonneg a b c x, triangularPDFReal_le hab.le c x⟩)
  exact hon.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
    simp [triangularPDFReal_of_notMem_Ioo hx]

/-- The entropy integral of a linear ramp which vanishes at `u` and takes the value `M` at `v`. -/
private theorem integral_ramp_mul_log {M : ℝ} (hM : M ≠ 0) (u v : ℝ) :
    ∫ x in u..v, M * (x - u) / (v - u) * Real.log (M * (x - u) / (v - u)) =
      (v - u) * M * (Real.log M / 2 - 1 / 4) := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  have hvu : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  have hramp (x : ℝ) : M / (v - u) * x - M / (v - u) * u = M * (x - u) / (v - u) := by ring
  have h := intervalIntegral.integral_comp_mul_sub (fun t ↦ t * Real.log t)
    (div_ne_zero hM hvu) (M / (v - u) * u) (a := u) (b := v)
  simp only [hramp, sub_self, mul_zero, zero_div, mul_div_cancel_right₀ _ hvu, integral_mul_log,
    smul_eq_mul] at h
  rw [h]
  field_simp
  ring

/-- **Differential entropy of the triangular law.** The triangular law on `(a, b)` with mode
`c ∈ [a, b]` has differential entropy `1/2 + log ((b - a) / 2)`, independently of the mode. -/
theorem differentialEntropy_triangularMeasure (hab : a < b) (hac : a ≤ c) (hcb : c ≤ b) :
    differentialEntropy (triangularMeasure a b c) =
      ((1 / 2 + Real.log ((b - a) / 2) : ℝ) : EReal) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hint := integrable_triangularPDFReal_mul_log a b c
  rw [triangularMeasure_eq_withDensity, funext (triangularPDF_eq_ofReal a b c),
    differentialEntropy_withDensity_ofReal (measurable_triangularPDFReal a b c).aemeasurable
      (.of_forall (triangularPDFReal_nonneg a b c)) hint]
  -- The entropy is minus the mean of the logarithm of the density, computed on the two branches.
  have hlog : Integrable (fun x ↦ Real.log (triangularPDFReal a b c x))
      (triangularMeasure a b c) := integrable_triangularMeasure_iff.2 hint
  have hsplit := integral_triangularMeasure_eq_intervalIntegral hac hcb hlog
  rw [integral_triangularMeasure_eq] at hsplit
  simp only [smul_eq_mul] at hsplit
  have hM : 2 / (b - a) ≠ 0 := div_ne_zero two_ne_zero hba
  have hleft : ∫ x in a..c, 2 * (x - a) / ((b - a) * (c - a)) *
      Real.log (triangularPDFReal a b c x) =
      (c - a) * (2 / (b - a)) * (Real.log (2 / (b - a)) / 2 - 1 / 4) := by
    rw [← integral_ramp_mul_log hM]
    refine intervalIntegral.integral_congr_Ioo_of_le hac fun x hx ↦ ?_
    simp only [triangularPDFReal_of_mem_Ioo_left hcb hx, div_mul_eq_mul_div, div_div]
  have hright : ∫ x in c..b, 2 * (b - x) / ((b - a) * (b - c)) *
      Real.log (triangularPDFReal a b c x) =
      (b - c) * (2 / (b - a)) * (Real.log (2 / (b - a)) / 2 - 1 / 4) := by
    -- The falling branch is the ramp from `b` back to `c`.
    have hramp := integral_ramp_mul_log hM b c
    rw [intervalIntegral.integral_symm, neg_eq_iff_eq_neg, ← neg_mul, ← neg_mul, neg_sub] at hramp
    rw [← hramp]
    refine intervalIntegral.integral_congr_Ioo_of_le hcb fun x hx ↦ ?_
    simp only [triangularPDFReal_of_mem_Ico_right hac (hac.trans_lt hx.1) ⟨hx.1.le, hx.2⟩,
      ← neg_sub b x, ← neg_sub b c, mul_neg, neg_div_neg_eq, div_mul_eq_mul_div, div_div]
  rw [hsplit, hleft, hright, Real.log_div two_ne_zero hba, Real.log_div hba two_ne_zero]
  congr 1
  field_simp
  ring

/-- **Differential entropy of the sum of two uniform variables.** The convolution of the uniform
laws on two intervals `(a, b]` and `(c, d]` of the same length `b - a > 0` has differential entropy
`1/2 + log (b - a)`, which exceeds the entropy `log (b - a)` of each of them by `1/2`. -/
theorem differentialEntropy_uniformMeasure_conv_uniformMeasure (hab : a < b)
    (h : b - a = d - c) :
    differentialEntropy (uniformMeasure a b ∗ uniformMeasure c d) =
      ((1 / 2 + Real.log (b - a) : ℝ) : EReal) := by
  rw [uniformMeasure_conv_uniformMeasure h, differentialEntropy_triangularMeasure (by linarith)
    (by linarith) (by linarith), show (b + d - (a + c)) / 2 = b - a by linarith]

end TauCeti.Probability
