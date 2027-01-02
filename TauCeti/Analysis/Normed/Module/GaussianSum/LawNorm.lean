/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.GaussianSum.Distribution
import TauCeti.MeasureTheory.Function.LpSeminorm.TailComparison

/-!
# Covariance comparison for standard Gaussian laws

A comparison of scalar Euclidean norms with two scale factors gives the same
comparison of the random norms of Gaussian sums, at every moment. Either factor may vanish.
Absorbing the factors into the vectors reduces this to the comparison of the norm tails,
`MeasureTheory.Measure.IsStandardGaussianLaw.measure_lt_norm_sum_smul_le_of_forall_dual`, which
`TauCeti.eLpNorm_le_rpow_inv_mul_of_measure_lt_le` integrates.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure.IsStandardGaussianLaw

variable {𝕜 ι κ E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {g : Measure 𝕜}

/-- A scaled Euclidean comparison of every scalar evaluation gives the same comparison
of the random norms with standard Gaussian coefficients, at every moment, including moments
below one and the essential supremum. The two tuples may have different lengths and the target
need not be complete. -/
theorem mul_lawNorm_le_mul_lawNorm_of_forall_dual (hg : IsStandardGaussianLaw g) (s : ℝ≥0∞)
    (x : ι → E) (y : κ → E) {A B : ℝ≥0}
    (h : ∀ f : StrongDual 𝕜 E, A * ‖WithLp.toLp 2 (fun i ↦ f (x i))‖ ≤
      B * ‖WithLp.toLp 2 (fun j ↦ f (y j))‖) :
    A * lawNorm g s x ≤ B * lawNorm g s y := by
  suffices lawNorm g s (((A : ℝ) : 𝕜) • x) ≤ lawNorm g s (((B : ℝ) : 𝕜) • y) by
    simpa only [lawNorm_smul, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg A.coe_nonneg,
      abs_of_nonneg B.coe_nonneg, ENNReal.ofReal_coe_nnreal] using this
  have hs (f : StrongDual 𝕜 E) : ∑ i, ‖f ((((A : ℝ) : 𝕜) • x) i)‖ ^ 2 ≤
      ∑ j, ‖f ((((B : ℝ) : 𝕜) • y) j)‖ ^ 2 := by
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, Pi.smul_apply,
      map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg A.coe_nonneg,
      abs_of_nonneg B.coe_nonneg, ← Finset.mul_sum] using
      pow_le_pow_left₀ (by positivity) (h f) 2
  have := hg.isProbabilityMeasure
  rw [lawNorm_def, lawNorm_def]
  refine (eLpNorm_le_rpow_inv_mul_of_measure_lt_le (C := 1)
    (aestronglyMeasurable_id.sum_smul_pi _) (aestronglyMeasurable_id.sum_smul_pi _)
    (fun t _ ↦ ?_) s).trans_eq (by rw [ENNReal.one_rpow, one_mul])
  rw [one_mul]
  exact hg.measure_lt_norm_sum_smul_le_of_forall_dual _ _ hs t

end MeasureTheory.Measure.IsStandardGaussianLaw
