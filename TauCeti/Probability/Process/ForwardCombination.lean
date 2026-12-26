/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.MeasureTheory.Function.ConvexIndicator

import TauCeti.Probability.Process.Stopping.Basic

/-!
# A stopping time dominated by forward convex combinations of stopping times

Let `ρ n` be stopping times, each of which exceeds a time `T` with high probability. There need not
be a stopping time exceeding `T` with high probability and below infinitely many of the `ρ n`: take
`ρ n` equal to `⊥` on an event `A n` and to `⊤` outside it, for independent events `A n` of the same
small probability. So estimates known up to each `ρ n` do not directly give one up to a common time.
Lemma 4.2 of Beiglböck and Siorpaes replaces the lower bound by an average: there are a stopping
time `ρ`, exceeding `T` with high probability, and forward convex weights `μ n` such that
`1_{s < ρ} ≤ 2 ∑ k, μ n k 1_{s < ρ k}` at the times `s` of prescribed countable sets. If a positive
linear functional of the indicators `1_{s < ρ k}` is at most `C` for every `k`, then it is at most
`2 C` for `1_{s < ρ}`. In the proof of the Bichteler–Dellacherie theorem, this functional gives the
mean variation of a process along a grid.

## Main statement

* `TauCeti.exists_isStoppingTime_one_le_two_mul_convexIndicator`: Lemma 4.2 of
  Beiglböck–Siorpaes.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014), Lemma 4.2.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/BichtelerDellacherie/ConvexCombination.lean` by Rémy Degenne, declaration
`exists_isStoppingTime_one_le_two_mul_convexIndicator`.
-/

public section

open Convexity MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ε : ℝ≥0∞}
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [FirstCountableTopology ι] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]

/-- **Lemma 4.2 of Beiglböck–Siorpaes.** Let `ρs k` be stopping times with `ρs k ≤ T` on a set of
measure at most `ε`, and let `D n` be countable sets of times before `T`. There are probability
vectors `μ n`, vanishing below `n`, and a stopping time `ρ`, with `ρ ≤ T` on a set of measure at
most `5 ε`, such that `1_{s < ρ} ≤ 2 ∑ k, μ n k 1_{s < ρs k}` for all `n` and all `s ∈ D n`.
The measure is arbitrary. -/
theorem exists_isStoppingTime_one_le_two_mul_convexIndicator {ρs : ℕ → Ω → WithTop ι}
    (hρs : ∀ k, IsStoppingTime 𝓕 (ρs k)) {T : ι} (hP : ∀ k, P {ω | ρs k ω ≤ T} ≤ ε)
    {D : ℕ → Set ι} (hD : ∀ n, (D n).Countable) (hDT : ∀ n, ∀ s ∈ D n, s ≤ T) :
    ∃ μ : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ k < n, (μ n).weights k = 0) ∧
      ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω ≤ T} ≤ 5 * ε ∧
        ∀ n, ∀ s ∈ D n, ∀ ω, s < ρ ω →
          1 ≤ 2 * (μ n).convexIndicator (fun k ↦ {ω | s < ρs k ω}) ω := by
  classical
  obtain ⟨μ, hμ, hμP⟩ := exists_convexWeights_forall_gt_half
    (P := P) (ε := ε) (A := fun k ↦ {ω | T < ρs k ω})
    fun k ↦ by simpa only [compl_ofPred, not_lt] using hP k
  refine ⟨μ, hμ, ?_⟩
  -- `ρ` is the first `s` in some `D n` at which the convex combination `c n s` is at most `1 / 2`
  let c (n : ℕ) (s : ι) : Ω → ℝ := (μ n).convexIndicator fun k ↦ {ω | s < ρs k ω}
  let σ (p : Σ n, D n) : Ω → WithTop ι :=
    {ω | c p.1 p.2 ω ≤ 1 / 2}.piecewise (fun _ ↦ (p.2 : ι)) fun _ ↦ ⊤
  have hσ (p : Σ n, D n) : IsStoppingTime 𝓕 (σ p) := by
    refine (isStoppingTime_const 𝓕 (p.2 : ι)).piecewise_top ?_
    rw [IsStoppingTime.measurableSpace_const]
    exact measurableSet_le ((μ p.1).measurable_convexIndicator (mΩ := 𝓕 p.2)
      fun k ↦ (hρs k).measurableSet_gt p.2) measurable_const
  have (n : ℕ) : Countable (D n) := (hD n).to_subtype
  refine ⟨fun ω ↦ ⨅ p, σ p ω, .iInf' hσ, ?_, fun n s hs ω hsρ ↦ ?_⟩
  · -- where all the convex combinations at `T` exceed `1 / 2`, `ρ = ⊤`
    refine (measure_mono fun ω hω ↦ ?_).trans hμP
    refine mem_compl fun hωμ ↦ (WithTop.coe_lt_top T).not_ge
      ((iInf_eq_top.2 fun p ↦ ?_).symm.trans_le hω)
    refine piecewise_eq_of_notMem _ _ _ (not_le.2 ((hωμ p.1).trans_le ?_))
    exact (μ p.1).convexIndicator_mono
      (fun k ω' hω' ↦ (WithTop.coe_le_coe.2 (hDT p.1 p.2 p.2.property)).trans_lt hω') ω
  · -- at `s ∈ D n` with `s < ρ`, the convex combination exceeds `1 / 2`, otherwise `ρ ≤ s`
    by_contra! h
    have hσs : σ ⟨n, s, hs⟩ ω = s :=
      piecewise_eq_of_mem _ _ _ (by simp only [mem_ofPred_eq, c]; linarith)
    exact (hsρ.trans_le (iInf_le (σ · ω) ⟨n, s, hs⟩)).ne' hσs

end TauCeti
