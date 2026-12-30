/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.UniqueSupremum
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.Probability.BrownianMotion.LevyTriplet
import TauCeti.Probability.LevyProcesses.Poisson.Basic

/-!
# Examples: Lévy processes which reach their supremum at a single time

* Brownian motion spends no time at zero, so it reaches its supremum at a single time.
* A Poisson process of rate `α` compensated at rate `1`, `t ↦ N t - t`, spends no time at zero: it
  can only be at `0` at integer times. This holds although its Lévy measure is finite and it has no
  Gaussian part. The Poisson process itself is at `0` at time `t` with probability `exp (-α t)`.
* The zero process shows that `TauCeti.DiffuseTime` cannot be dropped from
  `TauCeti.IsLevyProcessInLaw.ae_ae_apply_eq_runningSup_iff`: it reaches its supremum at every time.
-/

public section

open Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.LevyUniqueSupremum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Brownian motion spends no time at zero, by its Gaussian part. -/
theorem diffuseTime_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) : DiffuseTime B P :=
  (IsLevyProcess.of_isBrownianReal hB hm).diffuseTime_of_triplet
    (T := LevyTriplet.gaussian 0 (.mk (1 ^ 2) (sq_nonneg 1)))
    (by simpa using hB.hasLevyTriplet_map_const_add_const_mul 0 1) (.inl (by simp))

-- A Brownian path reaches its supremum over `[0, t]` only at its supremum time.
example {B : Ω → Cadlag ℝ} (hB : IsBrownianReal (fun t ω ↦ B ω t) P) (hm : Measurable B) :
    ∀ᵐ t ∂nnvolume, ∀ᵐ ω ∂P, ∀ s ≤ t,
      (B ω s = (B ω).runningSup t ∨ leftLim (B ω) s = (B ω).runningSup t) ↔
        s = (B ω).supTime t :=
  have hBt := Cadlag.measurable_iff_eval.1 hm
  (IsLevyProcess.of_isBrownianReal hB hBt).ae_ae_apply_eq_runningSup_iff
    (diffuseTime_of_isBrownianReal hB hBt)

section Poisson

variable {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}

-- The compensated Poisson process `N t - t` can only be at `0` at integer times.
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
  have h0 : P.map (N t) {0} = 0 := by
    rwa [Measure.map_apply (hN.measurable t) (measurableSet_singleton 0)]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} := by ext n; simp
  rw [(hN.hasLaw_eval t).map_eq, Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    hpre] at h0
  simp [poissonMeasure_singleton, (Real.exp_pos _).not_ge] at h0

end Poisson

-- The zero process does not spend zero time at `0`, and it reaches its supremum over `[0, t]` at
-- every time.
example [IsProbabilityMeasure P] :
    IsLevyProcess (fun t (_ : Ω) ↦ Cadlag.const (0 : ℝ) t) P ∧
      ∀ s t : ℝ≥0, Cadlag.const (0 : ℝ) s = (Cadlag.const (0 : ℝ)).runningSup t := by
  refine ⟨?_, fun s t ↦ by simp⟩
  simpa using IsLevyProcess.drift (P := P) 0

end TauCeti.Examples.LevyUniqueSupremum
