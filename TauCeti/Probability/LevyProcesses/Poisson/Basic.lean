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
* `TauCeti.IsLevyProcessInLaw.integral_eval_eq_tsum_of_poisson`: then `E f(X t)` is the Poisson
  average `∑ e^{-t r} (t r)^k / k! f(k)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Nat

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
  tendstoInMeasure := tendstoInMeasure_of_measure_ne_le_mul ENNReal.coe_ne_top
    fun _ _ hab ↦ (h.measure_eval_ne_le hab).trans_eq (mul_comm _ _)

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

/-- If `X 1` has the Poisson law of mean `r`, then `E f(X t)` is the Poisson average
`∑ e^{-t r} (t r)^k / k! f(k)`, for every `f` with values in a finite-dimensional real vector space:
the law of `X t` lives on the natural numbers, so no measurability of `f` is needed. When `f (X t)`
is not integrable, both sides are `0` by convention. -/
theorem integral_eval_eq_tsum_of_poisson {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hX : IsLevyProcessInLaw X P) {r : ℝ≥0}
    (h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (f : ℝ → E) (t : ℝ≥0) :
    ∫ ω, f (X t ω) ∂P = ∑' k : ℕ, (Real.exp (-(t * r)) * (t * r) ^ k / k !) • f k := by
  have hmap := hX.map_eval_eq_map_cast_poissonMeasure h1 t
  have hf : AEStronglyMeasurable f (P.map (X t)) := by
    rw [hmap, MeasurableEmbedding.natCast.aestronglyMeasurable_map_iff]
    exact .of_discrete
  rw [← integral_map (hX.aemeasurable t) hf, hmap, MeasurableEmbedding.natCast.integral_map,
    integral_poissonMeasure]
  simp

end TauCeti.IsLevyProcessInLaw
