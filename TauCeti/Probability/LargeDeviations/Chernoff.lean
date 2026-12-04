/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate

/-!
# Chernoff's bound for sample means

For a probability law `ν` on the real line, let `M_n` be the mean of `n + 1` independent
observations. The exponential Markov inequality `MeasureTheory.Measure.sampleMeanLaw_Ici_mul_le`
gives Chernoff's bound at a fixed slope,
`MeasureTheory.Measure.log_sampleMeanLaw_Ici_le_of_logMGF_le`: for `t ≥ 0` with
`ν.logMGF t ≤ r`, `log P(M_n ≥ x) ≤ (n + 1) (r - t x)`. Optimizing over `t`, with Jensen's
inequality for negative slopes, gives Chernoff's bound
`MeasureTheory.Measure.log_sampleMeanLaw_Ici_le`: for an integrable `ν`, `x` above the mean and
every `n`, `(n+1)⁻¹ log P(M_n ≥ x) ≤ -legendreRate (logMGF ν) x`.

The Chernoff argument follows `CKMA.logProbabilityRate_Ici_le` in lean-CKMA
(<https://github.com/bjbraams/lean-CKMA>), file `CKMA/Probability/LargeDeviations/Cramer.lean`,
adapted here with AI assistance (Claude) to laws. See also Dembo–Zeitouni,
*Large Deviations Techniques and Applications*, second edition, (2.2.11)–(2.2.12).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory.Measure

/-- **The exponential Markov inequality for real sample means.** For `t ≥ 0`, the probability
that the mean of `n + 1` observations from `ν` is at least `x`, times `exp (t (n + 1) x)`, is at
most the `(n + 1)`-st power of the exponential moment `∫ exp (t y) dν(y)`. -/
theorem sampleMeanLaw_Ici_mul_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t)
    (x : ℝ) (n : ℕ) :
    ν.sampleMeanLaw n (Ici x) * ENNReal.ofReal (Real.exp (t * ((n + 1 : ℕ) * x))) ≤
      (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν) ^ (n + 1) := by
  set ε := ENNReal.ofReal (Real.exp (t * ((n + 1 : ℕ) * x)))
  have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
  have hsub : Ici x ⊆ {y : ℝ | ε ≤
      ENNReal.ofReal (Real.exp ⟪((n + 1 : ℕ) : ℝ) • t, y⟫)} := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    simpa [RCLike.inner_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hy (mul_nonneg hn ht)
  calc ν.sampleMeanLaw n (Ici x) * ε
      ≤ ε * ν.sampleMeanLaw n {y | ε ≤
          ENNReal.ofReal (Real.exp ⟪((n + 1 : ℕ) : ℝ) • t, y⟫)} := by
        rw [mul_comm]
        gcongr
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp ⟪((n + 1 : ℕ) : ℝ) • t, y⟫) ∂ν.sampleMeanLaw n :=
        mul_meas_ge_le_lintegral₀ (by fun_prop) ε
    _ = (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν) ^ (n + 1) := by
        apply ENNReal.log_injective
        rw [← logMGF_def, Nat.cast_add_one, logMGF_sampleMeanLaw_smul, ENNReal.log_pow]
        simp [logMGF_def, RCLike.inner_apply, mul_comm]

/-- **Chernoff's bound at a fixed slope.** If `t ≥ 0` and `ν.logMGF t ≤ r`, then the mean `M_n`
of `n + 1` independent observations from `ν` satisfies `log P(M_n ≥ x) ≤ (n + 1) (r - t x)`. -/
theorem log_sampleMeanLaw_Ici_le_of_logMGF_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t r : ℝ} (ht : 0 ≤ t) (hr : ν.logMGF t ≤ r) (x : ℝ) (n : ℕ) :
    ENNReal.log (ν.sampleMeanLaw n (Ici x)) ≤ ((((n + 1 : ℕ) : ℝ) * (r - t * x) : ℝ) : EReal) := by
  have hM : ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν ≤ ENNReal.ofReal (Real.exp r) := by
    simpa [RCLike.inner_apply, mul_comm] using (logMGF_le_coe_iff t r).1 hr
  -- The exponential Markov inequality: `P(M_n ≥ x) ≤ exp ((n + 1) r - t (n + 1) x)`.
  have hP : ν.sampleMeanLaw n (Ici x) ≤
      ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * r - t * (((n + 1 : ℕ) : ℝ) * x))) := by
    rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
      ENNReal.le_div_iff_mul_le (by simp [Real.exp_pos]) (by simp)]
    refine (sampleMeanLaw_Ici_mul_le ν ht x n).trans ?_
    calc (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν) ^ (n + 1)
        ≤ ENNReal.ofReal (Real.exp r) ^ (n + 1) := by gcongr
      _ = ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * r)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine (ENNReal.log_monotone hP).trans_eq ?_
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- **Chernoff's bound.** For an integrable probability law `ν` on `ℝ` and `x` at least its mean,
the mean `M_n` of `n + 1` independent observations satisfies
`(n + 1)⁻¹ log P(M_n ≥ x) ≤ -legendreRate (logMGF ν) x` for every `n`. -/
theorem log_sampleMeanLaw_Ici_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {x : ℝ} (hx : ∫ y, y ∂ν ≤ x) (n : ℕ) :
    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x)) ≤
      -(legendreRate (logMGF ν) x : EReal) := by
  have hP1 : sampleMeanLaw ν n (Ici x) ≤ 1 := prob_le_one
  -- The left side is `≤ 0`, since `P(M_n ≥ x) ≤ 1`.
  have hL : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (by positivity))
      (by simpa using ENNReal.log_monotone hP1)
  rw [EReal.le_neg]
  refine coe_legendreRate_le_iff.2 ⟨EReal.le_neg.2 (by rwa [neg_zero]), fun t ↦ ?_⟩
  rw [EReal.le_neg, RCLike.inner_apply, conj_trivial]
  rcases lt_or_ge t 0 with ht | ht
  · -- Negative slopes: the left side is `≤ 0`, and `t x ≤ t m ≤ logMGF ν t` by Jensen.
    refine hL.trans (EReal.le_neg.2 ?_)
    rw [neg_zero, EReal.sub_nonpos]
    refine le_trans (EReal.coe_le_coe_iff.2
      (mul_le_mul_of_nonpos_right hx ht.le : x * t ≤ (∫ y, y ∂ν) * t)) ?_
    simpa [RCLike.inner_apply] using inner_integral_le_logMGF hν t
  · -- Nonnegative slopes: the exponential Markov inequality.
    rcases eq_top_or_lt_top (ν.logMGF t) with htop | hlt
    · rw [htop, EReal.sub_top, EReal.neg_bot]
      exact le_top
    set r := (ν.logMGF t).toReal
    have hr : ν.logMGF t = r := (EReal.coe_toReal hlt.ne (logMGF_ne_bot t)).symm
    rw [hr, ← EReal.coe_sub, ← EReal.coe_neg, neg_sub]
    calc ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x))
        ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ((((n + 1 : ℕ) : ℝ) * (r - t * x) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left (log_sampleMeanLaw_Ici_le_of_logMGF_le ν ht hr.le x n)
            (EReal.coe_nonneg.2 (by positivity))
      _ = ((r - x * t : ℝ) : EReal) := by
          rw [← EReal.coe_mul, inv_mul_cancel_left₀ (by positivity), mul_comm x t]

end MeasureTheory.Measure
