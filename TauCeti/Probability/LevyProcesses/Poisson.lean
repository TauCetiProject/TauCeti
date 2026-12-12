/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.Triplet
public import TauCeti.Probability.Process.Poisson.Regularization
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Lévy processes with Poisson marginals

A Poisson process of rate `α` (`TauCeti.Probability.IsFilteredPoissonProcess`) is a Lévy process
in law, and its natural-valued regularization is a Lévy process. The law of its value at time `t`
is the Poisson law of mean `α t`, with triplet `(α t, 0, α t δ₁)`; at `t = 1` this is the triplet
`(α, 0, α δ₁)`, whose drift is `α` because the jump `1` lies inside the truncation.

Conversely, if the law at time `1` of a Lévy process in law is the Poisson law of mean `r`, pushed
to `ℝ`, then its law at time `t` is the Poisson law of mean `t r`: the triplet `(r, 0, r δ₁)`
scales to `(t r, 0, t r δ₁)`.

## Main results

* `TauCeti.Probability.IsFilteredPoissonProcess.isLevyProcessInLaw`: a Poisson process is a Lévy
  process in law, and `TauCeti.Probability.IsFilteredPoissonProcess.isLevyProcess` a Lévy process
  if its paths are almost surely càdlàg.
* `TauCeti.Probability.IsFilteredPoissonProcess.exists_isLevyProcess_ae_eq`: a Poisson process has
  a natural-valued modification, all of whose paths are simple counting paths, that is a Lévy
  process.
* `TauCeti.Probability.IsFilteredPoissonProcess.hasLevyTriplet_map`: the law at time `t` has the
  triplet `(α t, 0, α t δ₁)`.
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
    exact ⟨h₁.aemeasurable, (h.measurable t).aemeasurable,
      h₁.map_eq.trans (h.hasLaw_eval t).map_eq.symm⟩
  tendstoInMeasure t := by
    refine (tendstoInMeasure_const (N t)).congr_of_tendsto_measure_ne ?_
    -- The event `N s ≠ N t` has probability at most `α ((t - s) + (s - t))`, which tends to `0`.
    have hrate : Tendsto (fun s : ℝ≥0 ↦ ((α * ((t - s) + (s - t)) : ℝ≥0) : ℝ≥0∞)) (𝓝 t)
        (𝓝 0) := by
      have : Tendsto (fun s : ℝ≥0 ↦ α * ((t - s) + (s - t))) (𝓝 t)
          (𝓝 (α * ((t - t) + (t - t)))) :=
        tendsto_const_nhds.mul
          ((tendsto_const_nhds.sub tendsto_id).add (tendsto_id.sub tendsto_const_nhds))
      simpa using ENNReal.tendsto_coe.2 this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrate (fun _ ↦ zero_le)
      fun s ↦ ?_
    rcases le_total s t with hst | hts
    · refine (h.measure_eval_ne_le hst).trans ?_
      rw [ENNReal.coe_mul]
      gcongr
      exact le_self_add
    · simp_rw [ne_comm (a := N t _)]
      refine (h.measure_eval_ne_le hts).trans ?_
      rw [ENNReal.coe_mul]
      gcongr
      exact le_add_self

/-- **A càdlàg Poisson process is a Lévy process.** -/
theorem isLevyProcess (h : IsFilteredPoissonProcess ℱ α N P)
    (hN : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω) : IsLevyProcess N P :=
  ⟨h.isLevyProcessInLaw, hN⟩

/-- **The regularized Poisson process is a Lévy process.** A Poisson process has a natural-valued
modification, all of whose paths are simple counting paths, which is a Lévy process. -/
theorem exists_isLevyProcess_ae_eq (h : IsFilteredPoissonProcess ℱ α N P) :
    ∃ M : ℝ≥0 → Ω → ℕ, (∀ t, (fun ω ↦ (M t ω : ℝ)) =ᵐ[P] N t) ∧
      (∀ ω, IsSimpleCountingPath (M · ω)) ∧ IsLevyProcess (fun t ω ↦ (M t ω : ℝ)) P := by
  obtain ⟨M, -, hM, hae, hP⟩ := h.exists_isSimpleCountingPath_version
  exact ⟨M, hae, hM, hP.isLevyProcess (ae_of_all _ fun ω ↦ (hM ω).isCadlag_natCast)⟩

/-- **The triplet of a Poisson process.** The law of `N t` has the triplet `(α t, 0, α t δ₁)`; at
`t = 1` it is `(α, 0, α δ₁)`. -/
theorem hasLevyTriplet_map (h : IsFilteredPoissonProcess ℱ α N P) (t : ℝ≥0) :
    HasLevyTriplet (P.map (N t)) (LevyTriplet.poisson (α * t)) := by
  rw [(h.hasLaw_eval t).map_eq]
  exact hasLevyTriplet_map_cast_poissonMeasure _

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
