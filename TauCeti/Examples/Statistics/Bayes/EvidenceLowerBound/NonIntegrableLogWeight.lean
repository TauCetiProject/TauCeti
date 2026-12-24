/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic

/-!
# The evidence lower bounds need an integrable log-weight

The upper bounds `MeasureTheory.Measure.elbo_le_log` and `MeasureTheory.Measure.iwElbo_le_log`
assume that the logarithm of the importance weight `w = dp/dq` is integrable under the proposal
`q`. This file shows that the assumption cannot be dropped, even when `p` is finite and
`q ≪ p`.

On `ℕ`, let `q` be the geometric law of parameter `1/2`, so `q{n} = 2^(-(n+1))`, and let
`p = q.withDensity (exp (-4^n))`, so that the weight is `w(n) = exp (-4^n)`. Then `p` is finite
with `p(ℕ) ≤ exp (-1) < 1`, and `w > 0`, so `q ≪ p`. But
`∫ |log w| dq = ∑ 2^(-(n+1)) 4^n = ∞`, so `log w` is not integrable, its Bochner integral is the
junk value `0`, and the evidence lower bound `elbo p q = L_1 = 0` lies strictly above the
log-evidence `log p(ℕ) < 0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples

private theorem isWeight_ae_eq :
    isWeight ((geometricMeasure unitInterval.half).withDensity
        fun n ↦ ENNReal.ofReal (Real.exp (-4 ^ n)))
        (geometricMeasure unitInterval.half)
      =ᵐ[geometricMeasure unitInterval.half] fun n ↦ Real.exp (-4 ^ n) := by
  filter_upwards [Measure.rnDeriv_withDensity _ (measurable_of_countable _)] with n hn
  rw [isWeight_def, hn, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem not_summable : ¬ Summable fun n : ℕ ↦
    (1 - (unitInterval.half : ℝ)) ^ n * unitInterval.half * ‖Real.log (Real.exp (-4 ^ n))‖ := by
  intro h
  have hle (n : ℕ) : (1 / 2 : ℝ) ≤
      (1 - (unitInterval.half : ℝ)) ^ n * unitInterval.half * ‖Real.log (Real.exp (-4 ^ n))‖ := by
    rw [Real.log_exp, norm_neg, Real.norm_of_nonneg (by positivity), unitInterval.coe_half]
    calc (1 / 2 : ℝ) ≤ 2 ^ n * (1 / 2) :=
          le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
      _ = (1 - 1 / 2) ^ n * (1 / 2) * 4 ^ n := by
        rw [mul_right_comm, ← mul_pow]; norm_num
  obtain ⟨n, hn⟩ :=
    (h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact (hle n).not_gt hn

/-- **The integrability of the log-weight is needed in the evidence lower bounds.** Let `q` be
the geometric law of parameter `1/2` on `ℕ` and `p` the measure with density `exp (-4^n)` with
respect to `q`. Then `p` is finite, of mass at most `exp (-1)`, and `q ≪ p`, but the logarithm of
the weight `dp/dq` is not `q`-integrable, and the evidence lower bound `elbo p q` and the first
importance-weighted bound `L_1` are the junk value `0`, strictly above the log-evidence. So the
integrability hypotheses of `MeasureTheory.Measure.elbo_le_log` and
`MeasureTheory.Measure.iwElbo_le_log` cannot be dropped. -/
theorem log_measureReal_lt_iwElbo_one_geometric :
    let q := geometricMeasure unitInterval.half
    let p := q.withDensity fun n ↦ ENNReal.ofReal (Real.exp (-4 ^ n))
    IsFiniteMeasure p ∧ p.real Set.univ ≤ Real.exp (-1) ∧ q ≪ p ∧
      ¬ Integrable (fun n ↦ Real.log (isWeight p q n)) q ∧
      Measure.elbo p q = 0 ∧ Measure.iwElbo p q 1 = 0 ∧
      Real.log (p.real Set.univ) < Measure.iwElbo p q 1 := by
  intro q p
  -- The mass of `p` is at most `exp (-1)`.
  have hmass : p Set.univ ≤ ENNReal.ofReal (Real.exp (-1)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ n, ENNReal.ofReal (Real.exp (-4 ^ n)) ∂q
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-1)) ∂q :=
          lintegral_mono fun n ↦ ENNReal.ofReal_le_ofReal <|
            Real.exp_le_exp.2 <| neg_le_neg <| one_le_pow₀ (by norm_num)
      _ = _ := by simp
  have hfin : IsFiniteMeasure p := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hreal : p.real Set.univ ≤ Real.exp (-1) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hmass
  -- The weight is positive, so `q ≪ p`.
  have hqp : q ≪ p := withDensity_absolutelyContinuous' (measurable_of_countable _).aemeasurable
    (Filter.Eventually.of_forall fun n ↦ ENNReal.ofReal_pos.2 (Real.exp_pos _) |>.ne')
  -- The log-weight is not integrable, so both bounds are `0`.
  have hint : ¬ Integrable (fun n ↦ Real.log (isWeight p q n)) q := by
    intro h
    have hhalf : unitInterval.half ≠ 0 := by
      rw [Ne, ← Subtype.coe_inj, unitInterval.coe_half]
      norm_num
    exact not_summable <| (integrable_geometricMeasure_iff hhalf).1 <|
      h.congr (isWeight_ae_eq.fun_comp Real.log)
  have helbo : Measure.elbo p q = 0 := by rw [Measure.elbo_def, integral_undef hint]
  -- The evidence is positive, since `q ≪ p`, and less than `1`.
  have hpos : 0 < p.real Set.univ :=
    ENNReal.toReal_pos (hqp.pos_mono (by simp)).ne' (measure_ne_top _ _)
  have hlog : Real.log (p.real Set.univ) < 0 :=
    Real.log_neg hpos (hreal.trans_lt (Real.exp_lt_one_iff.2 (by norm_num)))
  rw [Measure.iwElbo_one, helbo]
  exact ⟨hfin, hreal, hqp, hint, rfl, rfl, hlog⟩

end TauCeti.Examples
