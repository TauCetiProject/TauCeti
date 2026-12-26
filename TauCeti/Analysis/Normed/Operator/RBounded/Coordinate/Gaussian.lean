/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Coordinate.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.Probability.RandomSums.Gaussian.Maximum

/-!
# Lower Gaussian bounds for coordinate functionals

On the finite supremum space `ι → 𝕜`, the Gaussian bound of the coordinate functionals
weighted by `c` is at least `‖c‖₂ / √(log (card ι) / ((1 + ‖I‖) / 2) + 1)`. The denominator is
`√(2 log (card ι) + 1)` for real standard Gaussians and `√(log (card ι) + 1)` for normalized
circular complex Gaussians. Testing on the coordinate vectors gives the Euclidean norm of the
weights on the output, while the input is the maximum of independent standard Gaussian moduli.

In particular, for `n ≥ 1`, the unweighted coordinate family has Gaussian bound at least
`√(n / (4 log (2n)))`. Together with the exact R-bound `√n`, these coordinate tests form
the finite-dimensional model for comparing the two notions on supremum spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6.b, pp. 237–240.
* S. Kwapień, M. Veraar and L. Weis, *R-boundedness versus γ-boundedness*,
  Ark. Mat. 54 (2016), 125–145.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {ν : Measure 𝕜}

/-- **Weighted Gaussian coordinate lower bound.** The Gaussian bound of the coordinate
functionals weighted by `c` is at least their Euclidean weight norm divided by
`√(log (card ι) / ((1 + ‖I‖) / 2) + 1)`, which is `√(2 log (card ι) + 1)` over `ℝ` and
`√(log (card ι) + 1)` over `ℂ`. Empty index types and zero weights are allowed. -/
theorem div_sqrt_log_le_familyBound_range_smul_proj (hν : IsStandardGaussianLaw ν)
    (c : ι → 𝕜) :
    ENNReal.ofReal (‖WithLp.toLp 2 c‖ /
        √(Real.log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1)) ≤
      familyBound ν 2 2
        (range fun i ↦ c i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i) := by
  classical
  have := hν.isProbabilityMeasure
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  exact (ENNReal.div_le_div_left hν.lawNorm_two_pi_single_le _).trans
    (div_lawNorm_pi_single_le_familyBound_range_smul_proj hν.integral_id hν.integral_norm_sq c)

/-- **Gaussian coordinate lower bound.** The Gaussian bound of the coordinate functionals
on `ℓ∞ⁿ` is at least `√(n / (4 log (2n)))`, over either scalar field. At `n = 0` the
displayed lower bound is zero under the convention `0 / 0 = 0`. -/
theorem sqrt_div_log_le_familyBound_range_proj (hν : IsStandardGaussianLaw ν) :
    ENNReal.ofReal √((Fintype.card ι : ℝ) / (4 * Real.log (2 * Fintype.card ι))) ≤
      familyBound ν 2 2 (range (ContinuousLinearMap.proj (R := 𝕜)
        (φ := fun _ : ι ↦ 𝕜))) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  have hlog : 0 ≤ Real.log (Fintype.card ι) := Real.log_natCast_nonneg _
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := Real.one_half_le_log_of_two_le le_rfl
  have hden : Real.log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1 ≤
      4 * Real.log (2 * Fintype.card ι) := by
    have hdiv : Real.log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) ≤
        Real.log (Fintype.card ι) / (1 / 2) := by
      gcongr
      linarith [norm_nonneg (RCLike.I : 𝕜)]
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have h := div_sqrt_log_le_familyBound_range_smul_proj hν (1 : ι → 𝕜)
  simp only [Pi.one_apply, one_smul, PiLp.norm_eq_of_L2, norm_one, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  rw [Real.sqrt_div (by positivity)]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (Real.sqrt_le_sqrt hden)

end TauCeti.RBounded
