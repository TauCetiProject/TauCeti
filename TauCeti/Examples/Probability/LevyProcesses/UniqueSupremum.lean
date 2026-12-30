/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.UniqueSupremum
public import TauCeti.Probability.Process.Poisson.Filtered

/-!
# Examples: Lévy processes which reach their supremum at a single time

* Brownian motion spends no time at zero, so for Lebesgue-almost every horizon `t`, almost surely,
  it reaches its supremum over `[0, t]` at a single time.
* A Poisson process `N` of rate `α` with unit negative drift, `t ↦ N t - t`, which is the
  compensated Poisson process only when `α = 1`, spends no time at zero: at each fixed time which is
  not an integer it is almost surely nonzero. This holds although its Lévy measure is finite and it
  has no Gaussian part. The Poisson process itself is at `0` at time `t` with probability
  `exp (-α t)`.
* The zero process shows that `TauCeti.DiffuseTime` cannot be dropped from
  `TauCeti.IsLevyProcessInLaw.ae_ae_apply_eq_runningSup_or_leftLim_eq_runningSup_iff`: it reaches
  its supremum at every time.
-/

public section

open Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.LevyUniqueSupremum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A pre-Brownian motion spends no time at zero, since its laws at positive times are nondegenerate
Gaussian laws. -/
theorem diffuseTime_of_isPreBrownianReal {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    DiffuseTime B P := by
  refine diffuseTime_iff_ae_ne.2 ?_
  filter_upwards [Measure.ae_ne nnvolume 0] with t ht
  have := nullSingletonClass_gaussianReal (μ := 0) ht
  refine ae_of_ae_map (p := (· ≠ 0)) (hB.aemeasurable t) ?_
  rw [(hB.hasLaw_eval t).map_eq]
  exact Measure.ae_ne _ 0

-- For almost every horizon `t`, almost surely, a Brownian path reaches its supremum over `[0, t]`
-- only at its supremum time.
example {B : Ω → Cadlag ℝ} (hB : IsBrownianReal (fun t ω ↦ B ω t) P) (hm : Measurable B) :
    ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, ∀ s ≤ t,
      (B ω s = (B ω).runningSup t ∨ leftLim (B ω) s = (B ω).runningSup t) ↔
        s = (B ω).supTime t :=
  (IsLevyProcess.of_isBrownianReal hB
    (Cadlag.measurable_iff_eval.1 hm)).ae_ae_apply_eq_runningSup_or_leftLim_eq_runningSup_iff
      (diffuseTime_of_isPreBrownianReal hB.toIsPreBrownianReal)

section Poisson

variable {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}

-- The Poisson process with unit negative drift `N t - t` spends no time at zero: at each fixed time
-- which is not an integer it is almost surely nonzero.
example (hN : IsFilteredPoissonProcess ℱ α N P) : DiffuseTime (fun t ω ↦ N t ω - t) P := by
  refine diffuseTime_iff_ae_ne.2 ?_
  filter_upwards [(Set.countable_range ((↑) : ℕ → ℝ≥0)).ae_notMem nnvolume] with t ht
  filter_upwards [hN.ae_exists_nat_eq t] with ω ⟨n, hn⟩ h
  exact ht ⟨n, NNReal.coe_injective (by simpa [hn] using sub_eq_zero.1 h)⟩

-- The Poisson process is at `0` with positive probability at every time.
example (hN : IsFilteredPoissonProcess ℱ α N P) : ¬DiffuseTime N P := by
  intro h
  have : (ae nnvolume).NeBot := ae_neBot.2 fun h ↦ by simpa [h] using nnvolume_univ
  obtain ⟨t, ht⟩ := (diffuseTime_iff_measure_eq_zero.1 h).exists
  have h0 := hN.measureReal_eval_eq_zero t
  rw [measureReal_def, ht] at h0
  exact (Real.exp_pos _).ne h0

end Poisson

-- The zero process does not spend zero time at `0`, and it reaches its supremum over `[0, t]` at
-- every time.
example [IsProbabilityMeasure P] :
    IsLevyProcess (fun t (_ : Ω) ↦ Cadlag.const (0 : ℝ) t) P ∧
      ∀ s t : ℝ≥0, Cadlag.const (0 : ℝ) s = (Cadlag.const (0 : ℝ)).runningSup t := by
  refine ⟨?_, fun s t ↦ by simp⟩
  simpa using IsLevyProcess.drift (P := P) 0

end TauCeti.Examples.LevyUniqueSupremum
