/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.FourthMoment
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
import TauCeti.Probability.Distributions.Rademacher.Realization

/-!
# The fourth moment of sums of independent signs

For independent Rademacher signs `εᵢ` and real coefficients `aᵢ`,

  `E (∑ εᵢ aᵢ)⁴ = 3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`,

so the sum `S` of `n` signs has `E S⁴ = 3 n² - 2 n`. This is
`TauCeti.rademacherMoment_four_pow`, the average over all choices of signs, stated for random signs
on an arbitrary probability space. The second moment `∑ aᵢ²` is
`TauCeti.Probability.integral_norm_sum_smul_sq_eq_sum_norm_sq`.

## Main results

* `ProbabilityTheory.iIndepFun.integral_sum_mul_pow_four_rademacherMeasure`: the identity above.
-/

public section

open MeasureTheory TauCeti TauCeti.Probability

/-- **The fourth moment of a sum of independent signs.** For independent Rademacher signs `ε i` and
real coefficients `a i`, the fourth moment of `∑ εᵢ aᵢ` is `3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`. -/
theorem ProbabilityTheory.iIndepFun.integral_sum_mul_pow_four_rademacherMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ}
    (hε : iIndepFun ε P) (hlaw : ∀ i, HasLaw (ε i) rademacherMeasure P) (a : ι → ℝ) :
    ∫ ω, (∑ i, ε i ω * a i) ^ 4 ∂P = 3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  classical
  have := hε.isProbabilityMeasure
  have hS : MemLp (fun ω ↦ ∑ i, ε i ω * a i) 4 P :=
    memLp_finsetSum _ fun i _ ↦ ((hlaw i).memLp_rademacherMeasure 4).mul_const (a i)
  have h := congrArg ENNReal.toReal (hε.eLpNorm_sum_smul_eq_ofReal_rademacherMoment hlaw four_pos a)
  simp only [smul_eq_mul, ENNReal.ofReal_ofNat, toReal_eLpNorm,
    ENNReal.toReal_ofReal (rademacherMoment_nonneg _ _)] at h
  have h4 := lpNorm_natCast_pow_eq_integral_norm_pow hS.aestronglyMeasurable four_ne_zero
  simp only [Real.norm_eq_abs, (by decide : Even 4).pow_abs, Nat.cast_ofNat] at h4
  rw [← h4, h, rademacherMoment_four_pow]
