/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ruin.Basic
public import TauCeti.Probability.Ruin.ExponentialMartingale
import TauCeti.Probability.IndependentSeries.MaximalChernoff

/-!
# Lundberg's inequality

For a random walk `Sₙ = ∑ i ∈ Finset.range n, Y i` with measurable, independent, identically
distributed increments, and a rate `R ≥ 0` with `exp (R Y 0)` integrable and
`mgf (Y 0) P R ≤ 1`, the probability that the walk ever reaches a level `u` is at most
`exp (-(R u))`, for every real `u`. In particular the ruin probability from capital `u` is at most
`exp (-(R u))`. The adjustment coefficient, a positive solution of `mgf (Y 0) P R = 1`, is an
admissible rate, but every rate with `mgf (Y 0) P R ≤ 1` gives an exponential bound.

The bound is for the weak event `∃ n, u ≤ Sₙ`, which contains the strict ruin event of
`TauCeti.Probability.ruinProb`. Integrability of `exp (R Y 0)` must be assumed separately,
because Mathlib's `mgf` is zero when the exponential is not integrable. The inequality follows
from Doob's maximal inequality for the nonnegative martingale `exp (R Sₙ) / mgf (Y 0) P R ^ n`,
which dominates `exp (R Sₙ)` and has mean one: this is
`ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_exp_mul_of_prod_mgf_le` with
the bound `1` on the partial products `mgf (Y 0) P R ^ k`.

## Main results

* `TauCeti.Probability.measure_exists_le_sum_le_exp`: Lundberg's inequality for the event that
  the walk reaches `u`.
* `TauCeti.Probability.ruinProb_le_exp`: Lundberg's inequality for the ruin probability.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, Corollary 2, p. 80: Lundberg's inequality in the Cramér–Lundberg
  model.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 4.8.11, p. 262: the bound for normal increments by the exponential martingale.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℕ → Ω → ℝ} {R : ℝ}

/-- Lundberg's bound at a finite horizon: the walk reaches `u` by time `n` with probability at
most `exp (-(R u))`. -/
private theorem measure_exists_le_le_sum_le_exp (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hR : 0 ≤ R)
    (hint : Integrable (fun ω ↦ exp (R * Y 0 ω)) P) (hmgf : mgf (Y 0) P R ≤ 1) (u : ℝ) (n : ℕ) :
    P {ω | ∃ k ≤ n, u ≤ ∑ i ∈ Finset.range k, Y i ω} ≤ ENNReal.ofReal (exp (-(R * u))) := by
  have := hind.isProbabilityMeasure
  have hint' (i : ℕ) : Integrable (fun ω ↦ exp (R * Y i ω)) P :=
    ((hident i).comp (measurable_exp.comp (measurable_const_mul R))).integrable_iff.2 hint
  -- Every partial product of the moment-generating functions is `mgf (Y 0) P R ^ k ≤ 1`.
  have h := hind.measureReal_exists_partialSum_ge_le_exp_mul_of_prod_mgf_le hY hint' hR (n := n)
    (B := 1) (fun k _ ↦ by
      simpa [mgf_congr_identDistrib (hident _)] using pow_le_one₀ mgf_nonneg hmgf) u
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  simpa [partialSum_apply, neg_mul] using ENNReal.ofReal_le_ofReal h

/-- **Lundberg's inequality.** For measurable, independent, identically distributed increments
and `R ≥ 0` with `exp (R Y 0)` integrable and `mgf (Y 0) P R ≤ 1`, the probability that the walk
ever reaches the level `u` is at most `exp (-(R u))`, for every real `u`. -/
theorem measure_exists_le_sum_le_exp (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hR : 0 ≤ R)
    (hint : Integrable (fun ω ↦ exp (R * Y 0 ω)) P) (hmgf : mgf (Y 0) P R ≤ 1) (u : ℝ) :
    P {ω | ∃ n, u ≤ ∑ i ∈ Finset.range n, Y i ω} ≤ ENNReal.ofReal (exp (-(R * u))) := by
  -- Let the horizon tend to infinity along the increasing events.
  have hunion : {ω | ∃ n, u ≤ ∑ i ∈ Finset.range n, Y i ω} =
      ⋃ n, {ω | ∃ k ≤ n, u ≤ ∑ i ∈ Finset.range k, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨n, h⟩ ↦ ⟨n, n, le_rfl, h⟩, fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩⟩
  have hmono : Monotone fun n ↦ {ω | ∃ k ≤ n, u ≤ ∑ i ∈ Finset.range k, Y i ω} :=
    fun _ _ hab _ ⟨k, hk, h⟩ ↦ ⟨k, hk.trans hab, h⟩
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le (measure_exists_le_le_sum_le_exp hY hind hident hR hint hmgf u)

/-- **Lundberg's inequality for the ruin probability.** For measurable, independent, identically
distributed increments and `R ≥ 0` with `exp (R Y 0)` integrable and `mgf (Y 0) P R ≤ 1`, the
ruin probability from capital `u` is at most `exp (-(R u))`. -/
theorem ruinProb_le_exp (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hR : 0 ≤ R)
    (hint : Integrable (fun ω ↦ exp (R * Y 0 ω)) P) (hmgf : mgf (Y 0) P R ≤ 1) (u : ℝ) :
    ruinProb P Y u ≤ ENNReal.ofReal (exp (-(R * u))) := by
  rw [ruinProb_def]
  refine (measure_mono ?_).trans (measure_exists_le_sum_le_exp hY hind hident hR hint hmgf u)
  rintro ω ⟨n, hn⟩
  exact ⟨n, hn.le⟩

end TauCeti.Probability
