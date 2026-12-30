/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.LevyTriplet
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet

/-!
# Spectral positivity and Laplace exponents of scaled Brownian motion

A nonzero scalar multiple of Brownian motion with measurable coordinates is spectrally positive.
At the normalization with variance `2 t`, the time-one Laplace exponent is `s²` and its right
inverse at `q ≥ 0` is `√q`. This normalization gives an explicit instance of the first-passage
Laplace transform.
-/

public section

open MeasureTheory TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A nonzero real scalar multiple of Brownian motion with measurable coordinates is spectrally
positive. -/
theorem IsBrownianReal.isSpectrallyPositive_const_mul (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) {σ : ℝ} (hσ : σ ≠ 0) :
    IsSpectrallyPositive (fun t ω ↦ σ * B t ω) P := by
  have hL : IsLevyProcess (fun t ω ↦ σ * B t ω) P := by
    simpa using (IsLevyProcess.of_isBrownianReal hB hm).affine 0 σ
  have hT : HasLevyTriplet (P.map fun ω ↦ σ * B 1 ω)
      (.gaussian 0 (.mk (σ ^ 2) (sq_nonneg _))) := by
    simpa using hB.hasLevyTriplet_map_const_add_const_mul 0 σ
  exact (isSpectrallyPositive_iff hL hT).2 (by simp [← NNReal.coe_eq_zero, hσ])

/-- The time-one Laplace exponent of pre-Brownian motion scaled by `√2` is `s²` for every real
`s`. -/
theorem IsPreBrownianReal.logLaplace_map_sqrt_two_mul (hB : IsPreBrownianReal B P) (s : ℝ) :
    logLaplace (P.map fun ω ↦ √2 * B 1 ω) s = s ^ 2 := by
  have hT : HasLevyTriplet (P.map fun ω ↦ √2 * B 1 ω)
      (.gaussian 0 (.mk (√2 ^ 2) (sq_nonneg _))) := by
    simpa using hB.hasLevyTriplet_map_const_add_const_mul 0 √2
  rw [hasLevyTriplet_gaussian_iff.mp hT, logLaplace_def,
    cgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (√2 ^ 2) (sq_nonneg _))))]
  simp

/-- The right inverse of the time-one Laplace exponent of pre-Brownian motion scaled by `√2` is
`√q`. For `q < 0` there are no roots and both sides are zero. -/
theorem IsPreBrownianReal.logLaplaceRightInv_map_sqrt_two_mul (hB : IsPreBrownianReal B P)
    (q : ℝ) :
    logLaplaceRightInv (P.map fun ω ↦ √2 * B 1 ω) q = √q := by
  rw [logLaplaceRightInv_def]
  simp_rw [hB.logLaplace_map_sqrt_two_mul]
  by_cases hq : 0 ≤ q
  · have hroots : {s : ℝ | 0 ≤ s ∧ s ^ 2 = q} = {√q} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs, he⟩
        exact ((Real.sqrt_eq_iff_eq_sq hq hs).2 he.symm).symm
      · rintro rfl
        exact ⟨Real.sqrt_nonneg q, Real.sq_sqrt hq⟩
    rw [hroots, csSup_singleton]
  · have hroots : {s : ℝ | 0 ≤ s ∧ s ^ 2 = q} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro s ⟨_, hs⟩
      exact hq (hs ▸ sq_nonneg s)
    rw [hroots, Real.sSup_empty, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hq)]

end ProbabilityTheory
