/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.LargeDeviations.LegendreRate
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.LargeDeviations.Cramer.Real

/-!
# Examples: Cramér's theorem on the real line

* **The standard Gaussian law.** The Cramér rate is `x² / 2`, so the probability that the mean of
  `n + 1` independent standard Gaussians is at least `x ≥ 0` decays at the rate `x² / 2`
  (`TauCeti.Examples.Cramer.tendsto_log_sampleMeanLaw_Ici_gaussianReal`).
* **The rate need not be good.** The Cramér rate of the standard Cauchy law is identically `0`
  (`TauCeti.Examples.Cramer.legendreRate_logMGF_cauchyMeasure`), so its sublevel sets are not
  compact. The large deviation principle holds and says that no nonempty open set has exponentially
  small probability. This fits with the sample means being standard Cauchy too
  (`ProbabilityTheory.iIndepFun.hasLaw_average_cauchyMeasure`).
* **The tail limit needs `x` at least the mean.** For the point mass at `0` and `x = -1` the
  probability of `M_n ≥ x` is `1`, while the Cramér rate at `-1` is `∞`
  (`TauCeti.Examples.Cramer.not_tendsto_log_sampleMeanLaw_Ici_dirac`).
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Examples.Cramer

/-! ### The standard Gaussian law -/

/-- The logarithmic moment generating function of the standard Gaussian law is `t² / 2`. -/
theorem logMGF_gaussianReal_zero_one (t : ℝ) :
    (gaussianReal 0 1).logMGF t = ((t ^ 2 / 2 : ℝ) : EReal) := by
  rw [Measure.logMGF_eq_cgf_id (integrable_exp_mul_gaussianReal t), cgf_gaussianReal HasLaw.id]
  simp

/-- **Check: the Cramér rate of the standard Gaussian law** is `x² / 2`. -/
theorem legendreRate_logMGF_gaussianReal_zero_one (x : ℝ) :
    legendreRate (gaussianReal 0 1).logMGF x = ENNReal.ofReal (x ^ 2 / 2) := by
  refine le_antisymm (legendreRate_le_iff.2 fun t ↦ ?_)
    (EReal.coe_ennreal_le_coe_ennreal_iff.1 ?_)
  · rw [logMGF_gaussianReal_zero_one, Real.inner_apply, ← EReal.coe_sub,
      EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    exact EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg (t - x)])
  · refine le_trans (le_of_eq ?_) (sub_le_coe_legendreRate _ x x)
    rw [logMGF_gaussianReal_zero_one, Real.inner_apply, ← EReal.coe_sub,
      EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    congr 1
    ring

/-- **Check: the tail of the mean of standard Gaussians** decays at the rate `x² / 2`. -/
theorem tendsto_log_sampleMeanLaw_Ici_gaussianReal {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) *
      ENNReal.log ((gaussianReal 0 1).sampleMeanLaw n (Ici x))) atTop
        (𝓝 ((-(x ^ 2 / 2) : ℝ) : EReal)) := by
  have h := Measure.tendsto_log_sampleMeanLaw_Ici (gaussianReal 0 1)
    (memLp_id_gaussianReal 1 |>.integrable le_rfl) (x := x) (by simpa using hx)
  rwa [legendreRate_logMGF_gaussianReal_zero_one, EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity), ← EReal.coe_neg] at h

/-! ### The standard Cauchy law -/

/-- **Check: the Cramér rate of the standard Cauchy law** is identically `0`, as no exponential
moment is finite. -/
theorem legendreRate_logMGF_cauchyMeasure (x : ℝ) :
    legendreRate (cauchyMeasure 0 1).logMGF x = 0 := by
  refine legendreRate_eq_zero_iff.2 fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [Measure.logMGF_eq_top_iff.2 fun h ↦ ht ?_]
  · exact le_top
  have ht' : t ∈ integrableExpSet id (cauchyMeasure 0 1) := by
    simpa only [integrableExpSet, mem_ofPred_eq, Real.inner_apply, id_eq] using h
  rwa [integrableExpSet_id_cauchyMeasure 0 one_ne_zero, mem_singleton_iff] at ht'

/-- **Non-example: the rate in Cramér's theorem need not be good.** -/
theorem not_isGoodRateFunction_cauchyMeasure :
    ¬ IsGoodRateFunction (legendreRate (cauchyMeasure 0 1).logMGF) := fun h ↦ by
  have := h.isCompact_sublevel 0 ENNReal.zero_ne_top
  simp [legendreRate_logMGF_cauchyMeasure, not_compactSpace_iff.2 inferInstance,
    isCompact_univ_iff] at this

/-! ### Below the mean -/

/-- **Non-example: the tail limit fails below the mean.** For the point mass at `0`, the
probability of `M_n ≥ -1` is `1` for every `n`, and the Cramér rate at `-1` is `∞`. -/
theorem not_tendsto_log_sampleMeanLaw_Ici_dirac :
    ¬ Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) *
      ENNReal.log ((Measure.dirac (0 : ℝ)).sampleMeanLaw n (Ici (-1)))) atTop
        (𝓝 (-(legendreRate (Measure.dirac (0 : ℝ)).logMGF (-1) : EReal))) := by
  have hmass (n : ℕ) : (Measure.dirac (0 : ℝ)).sampleMeanLaw n (Ici (-1)) = 1 := by
    refine le_antisymm prob_le_one ?_
    refine le_trans ?_ (Measure.pow_measure_le_sampleMeanLaw_of_convex _ (convex_Ici _) n)
    simp
  have hrate : legendreRate (Measure.dirac (0 : ℝ)).logMGF (-1) = ∞ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    refine EReal.coe_ennreal_le_coe_ennreal_iff.1 ?_
    refine le_trans (le_of_eq ?_) (sub_le_coe_legendreRate _ (-r : ℝ) (-1))
    simp [Measure.logMGF_def, EReal.coe_nnreal_eq_coe_real]
  simp only [hmass, hrate, ENNReal.log_one, mul_zero]
  intro h
  simpa using tendsto_nhds_unique h tendsto_const_nhds

end TauCeti.Examples.Cramer
