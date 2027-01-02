/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.LargeDeviations.LegendreRate
import TauCeti.Analysis.Convex.Legendre.Basic
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.LargeDeviations.Cramer.FiniteDimensional
import TauCeti.Probability.LargeDeviations.Cramer.Real

/-!
# Examples: Cramér's theorem

* **Standard Gaussian vectors.** On a finite-dimensional real inner product space the Cramér rate of
  the standard Gaussian law is `‖x‖² / 2`
  (`TauCeti.Examples.Cramer.legendreRate_logMGF_stdGaussian`). It is a good rate function, and the
  means of independent standard Gaussian vectors satisfy the large deviation principle with it
  (`TauCeti.Examples.Cramer.hasLDP_sampleMeanLaw_stdGaussian`).
* **The standard Gaussian law on the real line.** The Cramér rate is `x² / 2`, so the probability
  that the mean of `n + 1` independent standard Gaussians is at least `x ≥ 0` decays at the rate
  `x² / 2` (`TauCeti.Examples.Cramer.tendsto_log_sampleMeanLaw_Ici_gaussianReal`).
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

/-! ### Standard Gaussian laws -/

section StdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The logarithmic moment generating function of the standard Gaussian law on a
finite-dimensional real inner product space is `‖t‖² / 2`. -/
theorem logMGF_stdGaussian (t : E) :
    (stdGaussian E).logMGF t = ((‖t‖ ^ 2 / 2 : ℝ) : EReal) := by
  have h := IsGaussian.lintegral_ofReal_exp_mul_dual (μ := stdGaussian E) (innerSL ℝ t) 1
  rw [variance_dual_stdGaussian, integral_strongDual_stdGaussian, innerSL_apply_norm] at h
  simp only [innerSL_apply_apply, one_mul, one_pow, mul_zero, zero_add, one_div,
    inv_mul_eq_div] at h
  rw [Measure.logMGF_def, h, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

/-- **Check: the Cramér rate of the standard Gaussian law** on a finite-dimensional real inner
product space is `‖x‖² / 2`. -/
theorem legendreRate_logMGF_stdGaussian (x : E) :
    legendreRate (stdGaussian E).logMGF x = ENNReal.ofReal (‖x‖ ^ 2 / 2) := by
  -- The half squared norm is its own Legendre transform.
  rw [legendreRate_def, funext logMGF_stdGaussian, ← coe_legendreTransformToReal
    (fenchelConjugate_coe_ne_top_of_quadratic_minorant one_pos 0 0 (fun t ↦ le_of_eq ?_) x),
    legendreTransformToReal_norm_sq_div_two, EReal.real_coe_toENNReal]
  rw [zero_apply]
  ring

/-- **Check: large deviations for the means of standard Gaussian vectors.** On a
finite-dimensional real inner product space, `x ↦ ‖x‖² / 2` is a good rate function, and the laws
of the means of `n + 1` independent standard Gaussian vectors satisfy the large deviation principle
with it at the inverse speed `(n + 1)⁻¹`. -/
theorem hasLDP_sampleMeanLaw_stdGaussian :
    IsGoodRateFunction (fun x : E ↦ ENNReal.ofReal (‖x‖ ^ 2 / 2)) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) (stdGaussian E).sampleMeanLaw
        (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 / 2)) := by
  have h := Measure.hasLDP_sampleMeanLaw (ν := stdGaussian E) prob_le_one
    (by simp [logMGF_stdGaussian])
  rwa [funext legendreRate_logMGF_stdGaussian] at h

end StdGaussian

/-- **Check: the Cramér rate of the standard Gaussian law on `ℝ`** is `x² / 2`. -/
theorem legendreRate_logMGF_gaussianReal_zero_one (x : ℝ) :
    legendreRate (gaussianReal 0 1).logMGF x = ENNReal.ofReal (x ^ 2 / 2) := by
  rw [← stdGaussian_real, legendreRate_logMGF_stdGaussian, Real.norm_eq_abs, sq_abs]

/-- **Check: the tail of the mean of standard Gaussians** beyond `x ≥ 0` decays at the rate
`x² / 2`. -/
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
moment at a parameter other than `0` is finite. -/
theorem legendreRate_logMGF_cauchyMeasure (x : ℝ) :
    legendreRate (cauchyMeasure 0 1).logMGF x = 0 := by
  refine legendreRate_eq_zero_iff.2 fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [Measure.logMGF_eq_top_iff.2 (by
    simpa only [Real.inner_apply] using not_integrable_exp_mul_id_cauchyMeasure 0 one_ne_zero ht)]
  exact le_top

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
