/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Cdf.BoundedLipschitzDist
public import TauCeti.Probability.RandomLaw.TendstoInLaw
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Conditional convergence in law on the real line and the Kolmogorov distance

For random probability laws `L n ω` on `ℝ` and a probability measure `ν` whose distribution
function is continuous, conditional convergence in law can be read off the Kolmogorov distance:
`TendstoInLawInProbability μ L ν` holds if and only if `kolmogorovDist (L n ω) ν → 0` in outer
probability, and `TendstoInLawAlmostSurely μ L ν` holds if and only if
`kolmogorovDist (L n ω) ν → 0` outer almost surely. The proof is deterministic: for probability
measures, closeness to `ν` in either distance forces closeness in the other, uniformly
(`ProbabilityTheory.exists_pos_forall_kolmogorovDist_lt_boundedLipschitzDist_lt` and, for a
continuous `cdf ν`,
`ProbabilityTheory.exists_pos_forall_boundedLipschitzDist_lt_kolmogorovDist_lt`), and
monotonicity of outer measure transfers the statements.

The continuity of `cdf ν` cannot be dropped: the point masses at `1 / n` converge to the point
mass at `0` in the bounded Lipschitz distance, while their Kolmogorov distance to it is `1`.

The Kolmogorov distance to a deterministic sequence of probability laws `νₙ` converging weakly to
a probability law `ν` with continuous distribution function may replace the Kolmogorov distance
to `ν`: by Pólya's theorem `kolmogorovDist νₙ ν → 0`, and the triangle inequality transfers
convergence in outer probability. Without the continuity of `cdf ν` weak convergence does not
give `kolmogorovDist νₙ ν → 0`, by the point masses above; the comparison then needs
`kolmogorovDist νₙ ν → 0` as a hypothesis.

## Main results

* `TauCeti.tendstoInLawInProbability_iff_tendsto_measure_kolmogorovDist`: the Kolmogorov form of
  conditional convergence in law in outer probability.
* `TauCeti.tendstoInLawAlmostSurely_iff_ae_tendsto_kolmogorovDist`: the Kolmogorov form of
  conditional convergence in law outer almost surely.
* `TauCeti.tendstoInLawInProbability_iff_kolmogorovDist`: both forms together.
* `TauCeti.tendsto_measure_kolmogorovDist_iff_of_tendsto_kolmogorovDist`,
  `TauCeti.tendsto_measure_kolmogorovDist_iff_of_tendsto`: comparison with a deterministic
  sequence of laws converging to `ν` in Kolmogorov distance, or weakly when `cdf ν` is
  continuous.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 2.11 and
  §23.2.1, pp. 332–333.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Kolmogorov form of conditional convergence in law in outer probability.** For random
probability laws on `ℝ` and a probability measure `ν` with continuous distribution function,
`L n` converges in law to `ν` in outer probability if and only if `kolmogorovDist (L n ω) ν`
tends to `0` in outer probability. -/
theorem tendstoInLawInProbability_iff_tendsto_measure_kolmogorovDist (μ : Measure Ω)
    (L : ℕ → Ω → Measure ℝ) (hL : ∀ n ω, IsProbabilityMeasure (L n ω)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : Continuous (cdf ν)) :
    TendstoInLawInProbability μ L ν ↔
      ∀ ε > 0, Tendsto (fun n ↦ μ {ω | ε < kolmogorovDist (L n ω) ν}) atTop (𝓝 0) := by
  rw [tendstoInLawInProbability_def]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hQ⟩ := exists_pos_forall_boundedLipschitzDist_lt_kolmogorovDist_lt ν hν hε
    obtain ⟨δ', hδ', hδ'δ⟩ := exists_between hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ' hδ')
      (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω (hω : ε < kolmogorovDist (L n ω) ν) ↦ ?_
    have := hL n ω
    exact hδ'δ.trans_le (not_lt.1 fun hlt ↦ (hQ _ hlt).not_gt hω)
  · obtain ⟨δ, hδ, hQ⟩ := exists_pos_forall_kolmogorovDist_lt_boundedLipschitzDist_lt ν hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (δ / 2) (half_pos hδ))
      (fun _ ↦ zero_le) fun n ↦
        measure_mono fun ω (hω : ε < boundedLipschitzDist (L n ω) ν) ↦ ?_
    have := hL n ω
    exact (half_lt_self hδ).trans_le (not_lt.1 fun hlt ↦ (hQ _ hlt).not_gt hω)

/-- **Kolmogorov form of conditional convergence in law outer almost surely.** For random
probability laws on `ℝ` and a probability measure `ν` with continuous distribution function,
`L n` converges in law to `ν` outer almost surely if and only if `kolmogorovDist (L n ω) ν`
tends to `0` for almost every `ω`. -/
theorem tendstoInLawAlmostSurely_iff_ae_tendsto_kolmogorovDist (μ : Measure Ω)
    (L : ℕ → Ω → Measure ℝ) (hL : ∀ n ω, IsProbabilityMeasure (L n ω)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : Continuous (cdf ν)) :
    TendstoInLawAlmostSurely μ L ν ↔
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ kolmogorovDist (L n ω) ν) atTop (𝓝 0) := by
  rw [tendstoInLawAlmostSurely_def]
  exact eventually_congr <| Eventually.of_forall fun ω ↦
    (ProbabilityMeasure.tendsto_kolmogorovDist_iff_tendsto_boundedLipschitzDist
      (μs := fun n ↦ ⟨L n ω, hL n ω⟩) (μ := ⟨ν, inferInstance⟩) hν).symm

/-- For random probability laws on `ℝ` and a probability measure `ν` with continuous
distribution function, conditional convergence in law in outer probability, respectively outer
almost surely, is convergence of the Kolmogorov distance to `ν` to `0` in outer probability,
respectively outer almost surely. -/
theorem tendstoInLawInProbability_iff_kolmogorovDist (μ : Measure Ω) (L : ℕ → Ω → Measure ℝ)
    (hL : ∀ n ω, IsProbabilityMeasure (L n ω)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Continuous (cdf ν)) :
    (TendstoInLawInProbability μ L ν ↔
      ∀ ε > 0, Tendsto (fun n ↦ μ {ω | ε < kolmogorovDist (L n ω) ν}) atTop (𝓝 0)) ∧
    (TendstoInLawAlmostSurely μ L ν ↔
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ kolmogorovDist (L n ω) ν) atTop (𝓝 0)) :=
  ⟨tendstoInLawInProbability_iff_tendsto_measure_kolmogorovDist μ L hL ν hν,
    tendstoInLawAlmostSurely_iff_ae_tendsto_kolmogorovDist μ L hL ν hν⟩

variable {ι : Type*} {l : Filter ι}

/-- If measures `νs i` on `ℝ` converge to `ν` in the Kolmogorov distance, then the Kolmogorov
distance from random measures `L i ω` to `νs i` tends to `0` in outer probability if and only if
the Kolmogorov distance from `L i ω` to `ν` does. -/
theorem tendsto_measure_kolmogorovDist_iff_of_tendsto_kolmogorovDist (μ : Measure Ω)
    (L : ι → Ω → Measure ℝ) {νs : ι → Measure ℝ} {ν : Measure ℝ}
    (h : Tendsto (fun i ↦ kolmogorovDist (νs i) ν) l (𝓝 0)) :
    (∀ ε > 0, Tendsto (fun i ↦ μ {ω | ε < kolmogorovDist (L i ω) (νs i)}) l (𝓝 0)) ↔
      ∀ ε > 0, Tendsto (fun i ↦ μ {ω | ε < kolmogorovDist (L i ω) ν}) l (𝓝 0) :=
  ⟨tendsto_measure_lt_of_le_add μ h fun i ω ↦ kolmogorovDist_triangle _ _ _,
    tendsto_measure_lt_of_le_add μ h fun i ω ↦ by
      simpa only [kolmogorovDist_comm (νs i)] using kolmogorovDist_triangle (L i ω) ν (νs i)⟩

/-- If probability measures `νs i` on `ℝ` converge weakly to a probability measure `ν` with
continuous distribution function, then the Kolmogorov distance from random measures `L i ω` to
`νs i` tends to `0` in outer probability if and only if the Kolmogorov distance from `L i ω` to
`ν` does. -/
theorem tendsto_measure_kolmogorovDist_iff_of_tendsto (μ : Measure Ω) (L : ι → Ω → Measure ℝ)
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : Continuous (cdf (ν : Measure ℝ)))
    (h : Tendsto νs l (𝓝 ν)) :
    (∀ ε > 0, Tendsto (fun i ↦ μ {ω | ε < kolmogorovDist (L i ω) (νs i)}) l (𝓝 0)) ↔
      ∀ ε > 0, Tendsto (fun i ↦ μ {ω | ε < kolmogorovDist (L i ω) ν}) l (𝓝 0) :=
  tendsto_measure_kolmogorovDist_iff_of_tendsto_kolmogorovDist μ L
    (ProbabilityMeasure.tendsto_kolmogorovDist_of_tendsto hν h)

end TauCeti
