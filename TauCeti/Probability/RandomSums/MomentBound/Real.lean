/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit
import TauCeti.Probability.RandomSums.MomentBound.Rademacher

/-!
# Positive moment multipliers for real random sums

Independent signs and standard real Gaussians share the same Kahane moment bound.
It gives a uniform comparison of finite subsums at different exponents in the first chaos.
Hence there is a finite multiplier from the moments of any nonzero order to those of any finite
order (`TauCeti.exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- For a real unit or standard Gaussian probability law, Kahane's constant compares
any two positive finite moments of random sums in a real seminormed space. -/
theorem momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MomentBound ν E (.ofReal q) (.ofReal p) (kahaneConst p q) := by
  rcases hν with hν | hν
  · rw [Measure.isUnitLaw_iff_eq_rademacherMeasure.1 hν]
    exact momentBound_rademacherMeasure hp hq
  · rw [Measure.isStandardGaussianLaw_iff_eq_gaussianReal.1 hν]
    refine MomentBound.of_separationQuotient (momentBound_iff.2 fun n x ↦ ?_)
    simpa only [← Measure.lawNorm_gaussianReal, Measure.lawNorm_def] using
      eLpNorm_gaussianSumCLM_le_kahaneConst_mul (q := q) hp x

/-- For a real unit or standard Gaussian probability law, there is a finite multiplier from the
moment norms of any order `p ≠ 0`, possibly infinite, to those of any order `q ≠ ∞`, possibly zero,
of random sums in a real seminormed space. -/
theorem exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ ∞) :
    ∃ K : ℝ≥0, MomentBound ν E q p K :=
  exists_momentBound_of_forall_ofReal
    (fun hp hq ↦ ⟨_, momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real hν hp hq⟩) hp hq

end TauCeti
