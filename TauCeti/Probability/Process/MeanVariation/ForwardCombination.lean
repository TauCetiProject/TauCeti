/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.MeanVariation.Basic

import TauCeti.Probability.Process.ForwardCombination

/-!
# Bounding the mean variation along all grids before a single stopping time

Let `D n` be an increasing sequence of finite sets of times and suppose that, for each `n`, the mean
variation of a bounded process `Y` along `D n` is bounded before a stopping time `ρ n`, uniformly in
`n`. If the filtration is right-continuous, then the `ρ n` can be replaced by a single stopping time
`ρ`, at the cost of larger constants.

The `ρ n` need not have a useful limit, but there is a stopping time `ρ` whose indicators
`1_{s < ρ}` are dominated, at the times `s ∈ D n`, by twice a convex combination of the
`1_{s < ρ k}` with `k ≥ n` (`TauCeti.exists_isStoppingTime_one_le_two_mul_convexIndicator`). As the
mean variation along `D n` is controlled by the one along the finer grid `D k`
(`TauCeti.stoppedMeanVariation_le_of_subset`), it is bounded before `ρ` along every `D n`. This is a
step of the proof by Beiglböck and Siorpaes that bounded good integrators are locally
quasimartingales.

## Main statement

* `TauCeti.exists_isStoppingTime_forall_stoppedMeanVariation_le`: from one stopping time for each
  grid to one stopping time for all grids.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014), proof of Theorem 2.1.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/BichtelerDellacherie/Main.lean` by Rémy Degenne, a step of the proof of
`exists_isStoppingTime_isQuasimartingale`.
-/

public section

open Convexity MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Y : ι → Ω → E} {K C : ℝ}
  {D : ℕ → Finset ι} {T : ι} {ε : ℝ≥0∞}
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [FirstCountableTopology ι] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]

/-- **One stopping time for all grids.** Let the filtration be right-continuous, let `D n` be
increasing finite sets of times before `T`, and suppose that `Y` is bounded by `K` at these times.
If for every `n` the mean variation of `Y` along `D n` before a stopping time `ρs n` is at most `C`,
with `ρs n ≤ T` on a set of measure at most `ε`, then there is a stopping time `ρ`, with `ρ ≤ T` on
a set of measure at most `5 ε`, such that the mean variation of `Y` before `ρ` is at most
`2 (C + 2 K P(Ω))` along every `D n`. -/
theorem exists_isStoppingTime_forall_stoppedMeanVariation_le
    (hY : ∀ n, ∀ s ∈ D n, AEStronglyMeasurable (Y s) P) (hK : 0 ≤ K)
    (hYK : ∀ n, ∀ s ∈ D n, ∀ᵐ ω ∂P, ‖Y s ω‖ ≤ K) (hD : Monotone D)
    (hDT : ∀ n, ∀ s ∈ D n, s ≤ T) {ρs : ℕ → Ω → WithTop ι}
    (hρs : ∀ n, IsStoppingTime 𝓕 (ρs n)) (hP : ∀ n, P {ω | ρs n ω ≤ T} ≤ ε)
    (hC : ∀ n, stoppedMeanVariation Y 𝓕 P (D n) (ρs n) ≤ C) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω ≤ T} ≤ 5 * ε ∧
      ∀ n, stoppedMeanVariation Y 𝓕 P (D n) ρ ≤ 2 * (C + 2 * K * P.real Set.univ) := by
  obtain ⟨μ, hμ, ρ, hρ, hρP, hρμ⟩ := exists_isStoppingTime_one_le_two_mul_convexIndicator hρs hP
    (fun n ↦ (D n).countable_toSet) hDT
  refine ⟨ρ, hρ, hρP, fun n ↦ ?_⟩
  -- the indicators `1_{s < ρ}` are dominated by a combination of the `1_{s < ρs k}`
  have h_le : stoppedMeanVariation Y 𝓕 P (D n) ρ ≤ ∑ k ∈ (μ n).weights.support,
      2 * (μ n).weights k * stoppedMeanVariation Y 𝓕 P (D n) (ρs k) := by
    refine stoppedMeanVariation_le_sum (fun s _ ↦ 𝓕.le s _ (hρ.measurableSet_gt s))
      (fun k _ s _ ↦ 𝓕.le s _ ((hρs k).measurableSet_gt s)) fun s hs ↦ .of_forall fun ω ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum, ← StdSimplex.convexIndicator_apply]
    refine Set.indicator_apply_le' (fun hω ↦ hρμ n s hs ω hω) fun _ ↦ ?_
    exact mul_nonneg zero_le_two (StdSimplex.convexIndicator_nonneg _ _ _)
  -- only the `k ≥ n` contribute, and `D n ⊆ D k` for them
  have h_term (k : ℕ) (hk : k ∈ (μ n).weights.support) :
      stoppedMeanVariation Y 𝓕 P (D n) (ρs k) ≤ C + 2 * K * P.real Set.univ := by
    have hnk : n ≤ k := not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 hk (hμ n k h)
    exact (stoppedMeanVariation_le_of_subset (hY k) hK (hYK k) (hρs k) (hD hnk)).trans
      (add_le_add_left (hC k) _)
  calc stoppedMeanVariation Y 𝓕 P (D n) ρ
      ≤ ∑ k ∈ (μ n).weights.support,
        2 * (μ n).weights k * (C + 2 * K * P.real Set.univ) :=
        h_le.trans <| Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (h_term k hk)
          (mul_nonneg zero_le_two ((μ n).weights_nonneg k))
    _ = 2 * (C + 2 * K * P.real Set.univ) := by
        have h_total : ∑ k ∈ (μ n).weights.support, (μ n).weights k = 1 := (μ n).total
        rw [← Finset.sum_mul, ← Finset.mul_sum, h_total, mul_one]

end TauCeti
