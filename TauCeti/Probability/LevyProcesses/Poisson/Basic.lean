/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.Triplet
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Lévy processes with Poisson marginals

A Poisson process of rate `α` (`TauCeti.Probability.IsFilteredPoissonProcess`) is a Lévy process
in law. The law of its value at time `t` is the Poisson law of mean `α t`, with triplet
`(α t, 0, α t δ₁)`; at `t = 1` this is the triplet `(α, 0, α δ₁)`, whose drift is `α` because the
jump `1` lies inside the truncation. Its natural-valued regularization is a Lévy process
(`TauCeti.Probability.IsFilteredPoissonProcess.exists_isLevyProcess_version`, in
`TauCeti.Probability.LevyProcesses.Poisson.Regularization`).

Conversely, if the law at time `1` of a Lévy process in law is the Poisson law of mean `r`, pushed
to `ℝ`, then its law at time `t` is the Poisson law of mean `t r`: the triplet `(r, 0, r δ₁)`
scales to `(t r, 0, t r δ₁)`.

## Main results

* `TauCeti.Probability.IsFilteredPoissonProcess.isLevyProcessInLaw`: a Poisson process is a Lévy
  process in law.
* `TauCeti.Probability.IsFilteredPoissonProcess.hasLevyTriplet_map_eval`: the law at time `t` of a
  Poisson process of rate `α` has the triplet `(α t, 0, α t δ₁)`.
* `TauCeti.IsLevyProcessInLaw.map_eval_eq_map_cast_poissonMeasure`: if `X 1` has the Poisson law
  of mean `r`, then `X t` has the Poisson law of mean `t r`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}

/-- **A Poisson process is a Lévy process in law.** Its increments are independent with the
Poisson law of mean `α (t - s)`, and `P (N s ≠ N t) ≤ α |t - s|` gives continuity in
probability. -/
theorem isLevyProcessInLaw (h : IsFilteredPoissonProcess ℱ α N P) : IsLevyProcessInLaw N P where
  measurable := h.measurable
  ae_eval_zero := h.eval_zero_ae_eq_zero
  hasIndepIncrements := h.hasIndepIncrements
  identDistrib_eval_add_sub s t := by
    have h₁ := h.hasLaw_sub (le_self_add : s ≤ s + t)
    rw [add_tsub_cancel_left] at h₁
    exact h₁.identDistrib (h.hasLaw_eval t)
  tendstoInMeasure t := by
    refine (tendstoInMeasure_const (N t)).congr_of_tendsto_measure_ne ?_
    -- The values at `s` and `t` differ with probability at most `α |t - s|`.
    have hle (s : ℝ≥0) : P {ω | N t ω ≠ N s ω} ≤ (α : ℝ≥0∞) * edist s t := by
      rw [eDist_nnDist, NNReal.nnDist_eq]
      rcases le_total s t with hst | hts
      · refine (h.measure_eval_ne_le hst).trans ?_
        gcongr
        exact_mod_cast le_max_right _ _
      · simp_rw [ne_comm (a := N t _)]
        refine (h.measure_eval_ne_le hts).trans ?_
        gcongr
        exact_mod_cast le_max_left _ _
    have hlim : Tendsto (fun s : ℝ≥0 ↦ (α : ℝ≥0∞) * edist s t) (𝓝 t) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (tendsto_id.edist (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 ↦ t) (𝓝 t) (𝓝 t)))
        (Or.inr ENNReal.coe_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle

/-- The law at time `t` of a Poisson process of rate `α` has the triplet `(α t, 0, α t δ₁)`. -/
theorem hasLevyTriplet_map_eval (h : IsFilteredPoissonProcess ℱ α N P) (t : ℝ≥0) :
    HasLevyTriplet (P.map (N t)) (LevyTriplet.poisson (α * t)) :=
  hasLevyTriplet_poisson_iff.2 (h.hasLaw_eval t).map_eq

end TauCeti.Probability.IsFilteredPoissonProcess

namespace TauCeti.IsLevyProcessInLaw

variable {X : ℝ≥0 → Ω → ℝ}

/-- If `X 1` has the Poisson law of mean `r`, then `X t` has the Poisson law of mean `t r`. -/
theorem map_eval_eq_map_cast_poissonMeasure (hX : IsLevyProcessInLaw X P) {r : ℝ≥0}
    (h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (t : ℝ≥0) :
    P.map (X t) = (poissonMeasure (t * r)).map (Nat.cast : ℕ → ℝ) := by
  rw [← hasLevyTriplet_poisson_iff, ← LevyTriplet.smul_poisson]
  exact hX.hasLevyTriplet_map (h1 ▸ hasLevyTriplet_map_cast_poissonMeasure r) t

end TauCeti.IsLevyProcessInLaw
