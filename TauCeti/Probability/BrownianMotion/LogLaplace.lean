/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse

/-!
# Laplace exponent of scaled Brownian motion

The time-one law of pre-Brownian motion scaled by `σ` has Laplace exponent
`ψ(s) = σ² s² / 2` and right inverse `Φ(q) = √(2 q / σ²)`. This includes the convention
`Φ(q) = 0` when `q < 0` or `σ = 0`.
-/

public section

open MeasureTheory TauCeti
open scoped NNReal

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The time-one Laplace exponent of pre-Brownian motion scaled by `σ` is `σ² s² / 2` for every
real `s`. -/
theorem logLaplace_map_const_mul (hB : IsPreBrownianReal B P) (σ s : ℝ) :
    logLaplace (P.map fun ω ↦ σ * B 1 ω) s = σ ^ 2 * s ^ 2 / 2 := by
  have hLaw : HasLaw (fun ω ↦ σ * B 1 ω) (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg _))) P := by
    simpa using gaussianReal_const_mul (hB.hasLaw_eval 1) σ
  rw [hLaw.map_eq, logLaplace_def, cgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 _))]
  simp

/-- The right inverse of the time-one Laplace exponent of pre-Brownian motion scaled by `σ` is
`√(2 q / σ²)`. Both sides are zero for `q < 0` or `σ = 0`. -/
theorem logLaplaceRightInv_map_const_mul (hB : IsPreBrownianReal B P) (σ q : ℝ) :
    logLaplaceRightInv (P.map fun ω ↦ σ * B 1 ω) q = √(2 * q / σ ^ 2) := by
  rw [logLaplaceRightInv_def]
  simp_rw [hB.logLaplace_map_const_mul]
  by_cases hσ : σ = 0
  · subst σ
    by_cases hq : q = 0
    · have hroots : {s : ℝ | 0 ≤ s ∧ (0 : ℝ) ^ 2 * s ^ 2 / 2 = 0} = Set.Ici 0 := by
        ext s
        simp
      rw [hq, hroots, Real.sSup_of_not_bddAbove (not_bddAbove_Ici 0)]
      simp
    · have hroots : {s : ℝ | 0 ≤ s ∧ (0 : ℝ) ^ 2 * s ^ 2 / 2 = q} = ∅ := by
        ext s
        simp [Ne.symm hq]
      rw [hroots, Real.sSup_empty]
      simp
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  by_cases hq : 0 ≤ q
  · have harg : 0 ≤ 2 * q / σ ^ 2 := by positivity
    have hroots : {s : ℝ | 0 ≤ s ∧ σ ^ 2 * s ^ 2 / 2 = q} = {√(2 * q / σ ^ 2)} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs, he⟩
        refine ((Real.sqrt_eq_iff_eq_sq harg hs).2 ?_).symm
        exact (div_eq_iff hσ2.ne').2 (by linarith)
      · rintro rfl
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        rw [Real.sq_sqrt harg]
        have he := div_mul_cancel₀ (2 * q) hσ2.ne'
        linarith
    rw [hroots, csSup_singleton]
  · have hroots : {s : ℝ | 0 ≤ s ∧ σ ^ 2 * s ^ 2 / 2 = q} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro s ⟨_, hs⟩
      exact hq (hs ▸ by positivity)
    rw [hroots, Real.sSup_empty, Real.sqrt_eq_zero_of_nonpos (by
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hσ2.le)]

end ProbabilityTheory.IsPreBrownianReal
