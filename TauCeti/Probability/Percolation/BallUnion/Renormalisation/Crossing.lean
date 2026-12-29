/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.AnnulusCrossing
import Mathlib.Topology.Order.IntermediateValue

/-!
# Annulus crossings and percolation

A configuration of balls crosses the annulus at the scale `r` when a component of the ball union
meets the spheres of radii `r` and `2 r`. This file gives a criterion for a crossing in terms of
connected sets. It follows that a configuration which percolates crosses every annulus, so
percolation has probability `0` when the crossing probabilities tend to `0`, whatever the law of the
configuration.

For the Boolean model on `ℝ^d` with intensity `γ` and radius law `ν`, let `π(α)` be the probability
of the renormalisation event at the scale `α` and `ε(α) = ∫_{[α, ∞)} ρ ^ d ν(dρ)` the tail moment.
The two comparisons of
`TauCeti.Probability.Percolation.BallUnion.Renormalisation.AnnulusCrossing` are stated together, at
one scale of the annulus:

`π(α) ≤ P(CrossesAnnulus α) ≤ 21 ^ d π(α / 10) + 21 ^ d γ λ_d(B(0, 10)) ε(α / 10)`.

## Main results

* `MeasureTheory.Measure.crossesAnnulus_of_isPreconnected`: a preconnected part of the ball union
  which reaches both spheres gives a crossing.
* `MeasureTheory.Measure.Percolates.crossesAnnulus`: a configuration which percolates crosses the
  annulus at every scale `r ≥ 0`.
* `MeasureTheory.Measure.measure_percolates_eq_zero_of_tendsto_crossesAnnulus`: no percolation when
  the crossing probabilities tend to `0`.
* `TauCeti.booleanLaw_crossesAnnulus`: both inequalities for the Boolean model on `ℝ^d`.

## References

* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017): Proposition 12.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: Proposition 9.
-/

public section

open Filter MeasureTheory Metric Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### Crossings and connected sets -/

section Crossing

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] {μ : Measure (E × ℝ)} {r : ℝ}

/-- A preconnected part of the ball union with a point of norm at most `r` and a point of norm at
least `2 * r` crosses the annulus at the scale `r`. -/
theorem crossesAnnulus_of_isPreconnected {S : Set E} (hS : IsPreconnected S)
    (hSμ : S ⊆ μ.ballUnion) {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxr : ‖x‖ ≤ r)
    (hyr : 2 * r ≤ ‖y‖) : μ.CrossesAnnulus r := by
  have hr : 0 ≤ r := (norm_nonneg x).trans hxr
  have h := hS.intermediate_value hx hy continuous_norm.continuousOn
  obtain ⟨a, ha, har⟩ := h ⟨hxr, by linarith⟩
  obtain ⟨b, hb, hbr⟩ := h ⟨by linarith, hyr⟩
  exact crossesAnnulus_iff.2 ⟨a, b, har, hbr, hS.subset_connectedComponentIn ha hSμ hb⟩

/-- **Percolation crosses every annulus.** -/
theorem Percolates.crossesAnnulus (h : μ.Percolates) (hr : 0 ≤ r) : μ.CrossesAnnulus r := by
  obtain ⟨y, hy, hyr⟩ : ∃ y ∈ μ.originCluster, y ∉ ball 0 (2 * r) :=
    not_subset.1 fun hs ↦ percolates_iff.1 h (isBounded_ball.subset hs)
  rw [originCluster_def] at hy
  exact crossesAnnulus_of_isPreconnected isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)) hy
    (by simpa using hr) (by simpa using hyr)

/-- **No percolation when crossings become unlikely.** For any law `P` on configurations, if the
probability of crossing the annulus at the scale `r` tends to `0` as `r → ∞`, percolation has
probability `0`. -/
theorem measure_percolates_eq_zero_of_tendsto_crossesAnnulus {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (E × ℝ)}
    (h : Tendsto (fun r : ℝ ↦ P {ω | (N ω).CrossesAnnulus r}) atTop (𝓝 0)) :
    P {ω | (N ω).Percolates} = 0 :=
  nonpos_iff_eq_zero.1 <| ge_of_tendsto h <| (eventually_ge_atTop 0).mono fun _ hr ↦
    measure_mono fun _ hω ↦ Percolates.crossesAnnulus hω hr

end Crossing

end MeasureTheory.Measure

/-! ### The Boolean model on `ℝ^d` -/

namespace TauCeti

/-- **Annulus crossings in the Boolean model** on `ℝ^d`: the probability of crossing the annulus
between the spheres of radii `α` and `2 * α` is at least `π(α)` and at most
`21 ^ d π(α / 10) + 21 ^ d γ λ_d(ball 0 10) ε(α / 10)`. -/
theorem booleanLaw_crossesAnnulus (d : ℕ) (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν] (α : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).renormProb γ ν α ≤
        booleanLaw d γ ν {μ | μ.CrossesAnnulus α} ∧
      booleanLaw d γ ν {μ | μ.CrossesAnnulus α} ≤
        21 ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).renormProb γ ν (α / 10) +
          21 ^ d * γ * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 10) *
            ν.radiusTail d (α / 10) := by
  have h := isPoissonRandomMeasure_booleanLaw d γ ν
  have hle := h.measure_crossesAnnulus_le (α / 10)
  rw [mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0), finrank_euclideanSpace_fin, mul_add,
    ← mul_assoc, ← mul_assoc] at hle
  exact ⟨h.renormProb_le_measure_crossesAnnulus α, hle⟩

end TauCeti
