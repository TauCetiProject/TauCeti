/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FiniteMeasure.Concentration

/-!
# Local bounds away from energy concentration points

A small-energy estimate gives local uniform bounds for a subsequence away from its finite
concentration set. The source spaces and reference measures may vary along the sequence.

## References

* O. Chodosh, *Introduction to minimal surfaces*, Theorem 31.3.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.FiniteMeasure

/-- Suppose a sequence of finite measures has uniformly bounded mass on a compact metric space
and is accompanied by functions `q j` on spaces mapped into it by `f j`. Assume that small mass
on a ball gives a uniform upper bound for the values of `q j` over its concentric half-ball.
Then a subsequence converges weakly, and the functions along that subsequence are locally
uniformly bounded above away from the limit atoms of mass at least `ε`. The number of these
atoms multiplied by `ε` is bounded by the total mass bound. Every ball about one of these atoms
eventually has mass above any strictly smaller threshold. -/
theorem exists_strictMono_tendsto_and_locally_bounded_off_atoms
    {X : ℕ → Type*} {N : Type*} [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] (μ : ℕ → FiniteMeasure N)
    {f : ∀ j, X j → N} {q : ∀ j, X j → ℝ} (hq : ∀ j, BddAbove (range (q j)))
    {C ε : ℝ≥0} (hmass : ∀ j, (μ j).mass ≤ C) (hε : 0 < ε) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreg : ∀ x : N, ∀ r > 0, r ≤ r₀ → ∃ A : ℝ, ∀ j,
      (μ j : Measure N) (ball x r) < ε → ∀ y, f j y ∈ ball x (r / 2) → q j y ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : FiniteMeasure N, Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧
      let B : Set N := {x | (ε : ℝ≥0∞) ≤ (ν : Measure N) {x}}
      B.Finite ∧ (B.ncard : ℝ≥0∞) * ε ≤ C ∧
      (∀ x ∉ B, ∃ s > 0, ∃ A : ℝ, ∀ i y, f (φ i) y ∈ ball x s → q (φ i) y ≤ A) ∧
      ∀ x ∈ B, ∀ r > 0, ∀ ε' : ℝ≥0∞, ε' < ε →
        ∀ᶠ i in atTop, ε' < (μ (φ i) : Measure N) (ball x r) := by
  obtain ⟨φ, hφ, ν, hν, hB, hcount, hoff, hon⟩ :=
    exists_strictMono_tendsto_and_finite_setOf_le_measure_singleton μ hmass hε
  refine ⟨φ, hφ, ν, hν, hB, hcount, ?_, hon⟩
  intro x hx
  obtain ⟨s, hs, hsmall⟩ := hoff x hx
  let r := min s r₀
  have hr : 0 < r := lt_min hs hr₀
  have hsub : ball x r ⊆ closedBall x s :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  obtain ⟨A, hA⟩ := hreg x r hr (min_le_right _ _)
  obtain ⟨n, hn⟩ := eventually_atTop.1 hsmall
  choose a ha using hq
  refine ⟨r / 2, half_pos hr, max A (∑ i ∈ Finset.range n, |a (φ i)|), fun i y hy ↦ ?_⟩
  by_cases hi : n ≤ i
  · exact (hA (φ i) ((measure_mono hsub).trans_lt (hn i hi)) y hy).trans (le_max_left _ _)
  · refine (ha (φ i) (mem_range_self y)).trans ((le_abs_self _).trans ?_)
    exact (Finset.single_le_sum (fun k _ ↦ abs_nonneg (a (φ k)))
      (Finset.mem_range.2 (lt_of_not_ge hi))).trans (le_max_right _ _)

end MeasureTheory.FiniteMeasure
