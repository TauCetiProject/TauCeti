/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import TauCeti.Analysis.Normed.Module.SteinhausSum.CentralLimit
import TauCeti.Probability.Distributions.Steinhaus.Moment

/-!
# Positive moment multipliers for complex random sums

Uniform phases and standard circular Gaussians admit a finite multiplier between any two
positive finite moments, uniformly over the number of summands and the complex seminormed
space. The phase estimate follows from the real-sign Kahane comparisons; the same multiplier
passes to circular Gaussians through normalized phase blocks.

The result is stated using `TauCeti.MomentBound`, so it applies to finite subsums of an
infinite series and transfers convergence between moment exponents.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2, pp. 10–26.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- A complex unit law or standard circular Gaussian law admits a uniform finite multiplier
from any positive finite moment to any other, through any intermediate exponent `1 ≤ s`. This
multiplier need not be optimal, and the complex seminormed target need not be complete. -/
theorem momentBound_of_isUnitLaw_or_isStandardGaussianLaw
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p q s : ℝ} (hp : 0 < p) (hs : 1 ≤ s) :
    MomentBound ν E (.ofReal q) (.ofReal p)
      (4 * kahaneConst s q * kahaneConst p s) := by
  -- Random sums have the same moments in the Hausdorff quotient of `E`.
  suffices h : MomentBound ν (SeparationQuotient E) (.ofReal q) (.ofReal p)
      (4 * kahaneConst s q * kahaneConst p s) by
    refine momentBound_iff.2 fun n x ↦ ?_
    have hq (r : ℝ≥0∞) : eLpNorm (fun z : Fin n → ℂ ↦ ∑ i, z i • x i) r (Measure.pi fun _ ↦ ν) =
        eLpNorm (fun z : Fin n → ℂ ↦ ∑ i, z i • SeparationQuotient.mk (x i)) r
          (Measure.pi fun _ ↦ ν) := by
      refine eLpNorm_congr_eNorm_ae ?_ ?_ (ae_of_all _ fun z ↦ ?_)
      · exact Continuous.aestronglyMeasurable (by fun_prop)
      · exact Continuous.aestronglyMeasurable (by fun_prop)
      have hz : SeparationQuotient.mk (∑ i, z i • x i) = ∑ i, z i • SeparationQuotient.mk (x i) :=
        (map_sum (SeparationQuotient.mkCLM ℂ E) (fun i ↦ z i • x i) Finset.univ).trans (by simp)
      rw [← hz, ← ofReal_norm, ← ofReal_norm, SeparationQuotient.norm_mk]
    rw [hq, hq]
    exact momentBound_iff.1 h n _
  have hphase (n : ℕ) (x : Fin n → SeparationQuotient E) :
      steinhausMoment q x ≤
        (4 * kahaneConst s q * kahaneConst p s : ℝ≥0) * steinhausMoment p x := by
    have h := (independentPhases_addCircle (ι := Fin n)).eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul
      x (p := q) hp hs
    rw [(independentPhases_addCircle (ι := Fin n)).eLpNorm_sum_smul_eq_ofReal_steinhausMoment
      (Equiv.refl _) x q,
      (independentPhases_addCircle (ι := Fin n)).eLpNorm_sum_smul_eq_ofReal_steinhausMoment
      (Equiv.refl _) x p] at h
    rw [← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (NNReal.coe_nonneg _) (steinhausMoment_nonneg x))).1 (by
        simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id,
          NNReal.coe_mul, NNReal.coe_ofNat] using h)
  rcases hν with hν | hν
  · rw [Measure.isUnitLaw_iff_eq_phaseLaw.1 hν]
    apply momentBound_iff.2
    intro n x
    rw [← Measure.lawNorm_def, ← Measure.lawNorm_def, Measure.lawNorm_phaseLaw,
      Measure.lawNorm_phaseLaw, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hphase n x)
  · rw [Measure.isStandardGaussianLaw_iff_eq_properComplexGaussianScalar.1 hν]
    apply momentBound_iff.2
    intro n x
    simpa only [ENNReal.ofReal_coe_nnreal] using
      eLpNorm_complexGaussianSum_le_mul_of_steinhausMoment_le hp hphase x

end TauCeti
