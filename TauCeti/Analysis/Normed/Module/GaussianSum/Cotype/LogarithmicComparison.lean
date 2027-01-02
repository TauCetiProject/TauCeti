/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Comparison

/-!
# Logarithmic Gaussian comparison at cotype two

In a real normed space with Gaussian cotype two constant `C`, Gaussian second moments are
bounded by `4 * √(log (2 * C))` times Rademacher second moments. Consequently its Rademacher
cotype two constant is at most `4 * C * √(log (2 * C))`. Completeness is not required, and the
zero space is included.

These are the real second-moment forms of the comparison theorems in
`TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Comparison`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 71–73.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : ℝ≥0}

/-- **Gaussian comparison with an excess threshold.** If the Gaussian cotype-two constant
times the `L²` norm of `max (|g| - t) 0` is at most one half, the Gaussian second moment
is at most `2 * t` times the Rademacher second moment. -/
theorem HasGaussianCotype.gaussianSecondMoment_le_of_excess
    [DecidableEq ι] (hE : HasGaussianCotype E 2 C) {t : ℝ} (ht : 0 ≤ t)
    (hCt : (C : ℝ≥0∞) *
      eLpNorm (fun r : ℝ ↦ max (|r| - t) 0) 2 (gaussianReal 0 1) ≤ 1 / 2) (x : ι → E) :
    gaussianSecondMoment x ≤ 2 * t * rademacherSecondMoment x := by
  have hc := TypeCotype.cot_gaussianReal_two_le_iff_hasGaussianCotype.mpr hE
  have h := TypeCotype.lawNorm_two_le_of_excess isStandardGaussianLaw_gaussianReal
    isUnitLaw_rademacherMeasure ht (E := E) (by
      simp only [Real.norm_eq_abs]
      exact (mul_le_mul' hc le_rfl).trans hCt) x
  rw [lawNorm_gaussianReal_two, lawNorm_rademacherMeasure_two,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * t)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (rademacherSecondMoment_nonneg x))).mp h

/-- **Logarithmic Gaussian comparison.** A real space of Gaussian cotype two with constant
`C` satisfies `G₂(x) ≤ 4 * √(log (2 * C)) * R₂(x)` for every finite tuple. This also applies
to the underlying real space of a complex normed space. -/
theorem HasGaussianCotype.gaussianSecondMoment_le_sqrt_log
    [DecidableEq ι] (hE : HasGaussianCotype E 2 C) (x : ι → E) :
    gaussianSecondMoment x ≤
      4 * Real.sqrt (Real.log (2 * C)) * rademacherSecondMoment x := by
  have h := TypeCotype.lawNorm_two_le_four_mul_sqrt_log_mul isStandardGaussianLaw_gaussianReal
    isUnitLaw_rademacherMeasure (TypeCotype.cot_gaussianReal_two_le_iff_hasGaussianCotype.mpr hE) x
  rw [lawNorm_gaussianReal_two, lawNorm_rademacherMeasure_two,
    ← ENNReal.ofReal_mul' (rademacherSecondMoment_nonneg x)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (rademacherSecondMoment_nonneg x))).mp h

namespace TypeCotype

/-- A bound `C` for the optimal Gaussian cotype-two constant gives the bound
`4 * C * √(log (2 * C))` for the optimal real-sign cotype-two constant. The Gaussian
constant can itself be substituted for `C` whenever it is finite. -/
theorem cot_rademacherMeasure_two_le_sqrt_log
    (hC : cot E (gaussianReal 0 1) 2 2 ≤ C) :
    cot E rademacherMeasure 2 2 ≤
      ENNReal.ofReal (4 * C * Real.sqrt (Real.log (2 * C))) := by
  refine (cot_two_le_four_mul_sqrt_log_mul isStandardGaussianLaw_gaussianReal
    isUnitLaw_rademacherMeasure hC).trans ((mul_le_mul' le_rfl hC).trans_eq ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul' C.coe_nonneg]
  congr 1
  ring

end TypeCotype

end TauCeti
