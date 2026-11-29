/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.BoundedLipschitzDist
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Conditional convergence in law of random laws

A random law is a map `L : Ω → Measure Y` from a measure space `(Ω, μ)` to the measures on a
pseudoemetric space `Y`; no measurability in `ω` is required. A sequence of random laws `L n`
converges in law to a measure `ν`

* *in outer probability* if, for every `ε > 0`, `μ {ω | ε < boundedLipschitzDist (L n ω) ν}`
  tends to `0`;
* *outer almost surely* if `boundedLipschitzDist (L n ω) ν` tends to `0` for `μ`-almost every
  `ω`.

Since Mathlib's `μ s` of a set `s` that need not be measurable is its outer measure, the first
mode needs no measurability hypothesis, and the second asks for a null set containing the
exceptional set. This is how conditional statements, such as the consistency of the bootstrap,
are stated: the bootstrap law of a statistic given the data is a random law.

If the distances `ω ↦ boundedLipschitzDist (L n ω) ν` are almost everywhere measurable and `μ`
is finite, the almost sure mode implies the mode in outer probability. Without measurability this
is not claimed: outer measure is not continuous along decreasing sequences of nonmeasurable sets.

## Main definitions

* `TauCeti.TendstoInLawInProbability μ L ν`: conditional convergence in law in outer
  probability.
* `TauCeti.TendstoInLawAlmostSurely μ L ν`: conditional convergence in law outer almost surely.

## Main results

* `TauCeti.TendstoInLawAlmostSurely.tendstoInLawInProbability`: for a finite measure and almost
  everywhere measurable distances, the almost sure mode implies the mode in outer probability.
* `TauCeti.tendsto_measure_lt_of_le_add`: convergence to `0` in outer probability passes to a
  function dominated by another one plus a deterministic term tending to `0`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §23.2.1,
  pp. 332–333.
* A. W. van der Vaart, J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer, 1996,
  Section 1.9.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω Y : Type*} [MeasurableSpace Ω]

section OuterProbability

variable {ι : Type*} {l : Filter ι}

/-- Convergence to `0` in outer probability is stable under deterministic perturbations that tend
to `0`: if `d i ω ≤ e i ω + c i` with `c i → 0`, and `μ {ω | ε < e i ω} → 0` for every `ε > 0`,
then `μ {ω | ε < d i ω} → 0` for every `ε > 0`. No measurability is needed. -/
theorem tendsto_measure_lt_of_le_add (μ : Measure Ω) {d e : ι → Ω → ℝ} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0)) (hle : ∀ i ω, d i ω ≤ e i ω + c i)
    (he : ∀ ε > 0, Tendsto (fun i ↦ μ {ω | ε < e i ω}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun i ↦ μ {ω | ε < d i ω}) l (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he (ε / 2) (half_pos hε))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (half_pos hε))] with i hi
  refine measure_mono fun ω (hω : ε < d i ω) ↦ (?_ : ε / 2 < e i ω)
  linarith [hle i ω]

end OuterProbability

variable [MeasurableSpace Y] [PseudoEMetricSpace Y]

/-- Random laws `L n ω` on a pseudoemetric space **converge in law to `ν` in outer probability**
under `μ` if, for every `ε > 0`, the outer probability that the bounded Lipschitz distance from
`L n ω` to `ν` exceeds `ε` tends to `0`. No measurability in `ω` is required. -/
def TendstoInLawInProbability (μ : Measure Ω) (L : ℕ → Ω → Measure Y) (ν : Measure Y) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε < boundedLipschitzDist (L n ω) ν}) atTop (𝓝 0)

/-- Random laws `L n ω` on a pseudoemetric space **converge in law to `ν` outer almost surely**
under `μ` if the bounded Lipschitz distance from `L n ω` to `ν` tends to `0` for `μ`-almost
every `ω`, that is, outside a `μ`-null set. No measurability in `ω` is required. -/
def TendstoInLawAlmostSurely (μ : Measure Ω) (L : ℕ → Ω → Measure Y) (ν : Measure Y) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun n ↦ boundedLipschitzDist (L n ω) ν) atTop (𝓝 0)

variable {μ : Measure Ω} {L : ℕ → Ω → Measure Y} {ν : Measure Y}

/-- The defining property of conditional convergence in law in outer probability. -/
theorem tendstoInLawInProbability_def :
    TendstoInLawInProbability μ L ν ↔ ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ μ {ω | ε < boundedLipschitzDist (L n ω) ν}) atTop (𝓝 0) :=
  Iff.rfl

/-- The defining property of conditional convergence in law outer almost surely. -/
theorem tendstoInLawAlmostSurely_def :
    TendstoInLawAlmostSurely μ L ν ↔
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ boundedLipschitzDist (L n ω) ν) atTop (𝓝 0) :=
  Iff.rfl

/-- For a finite measure `μ` and almost everywhere measurable distances
`ω ↦ boundedLipschitzDist (L n ω) ν`, conditional convergence in law outer almost surely implies
conditional convergence in law in outer probability. -/
theorem TendstoInLawAlmostSurely.tendstoInLawInProbability [IsFiniteMeasure μ]
    (hL : ∀ n, AEMeasurable (fun ω ↦ boundedLipschitzDist (L n ω) ν) μ)
    (h : TendstoInLawAlmostSurely μ L ν) : TendstoInLawInProbability μ L ν := by
  intro ε hε
  have hmk : ∀ᵐ ω ∂μ, ∀ n, boundedLipschitzDist (L n ω) ν = (hL n).mk _ ω :=
    ae_all_iff.2 fun n ↦ (hL n).ae_eq_mk
  have hcongr (n : ℕ) : μ {ω | ε < boundedLipschitzDist (L n ω) ν} = μ {ω | ε < (hL n).mk _ ω} :=
    measure_congr <| Eventually.set_eq <| (hL n).ae_eq_mk.mono fun ω hω ↦ by simp [hω]
  simp_rw [hcongr, ← measure_empty (μ := μ)]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
    (fun n ↦ measurableSet_lt measurable_const (hL n).measurable_mk) ?_
  filter_upwards [h, hmk] with ω hω hω'
  filter_upwards [hω.eventually (gt_mem_nhds hε)] with n hn
  simp [← hω' n, hn.le]

end TauCeti
