/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Inequality
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Topology.ConnectedComponents

/-!
# Annulus crossings and the renormalisation event

In the Poisson Boolean model on a real normed space of finite dimension `d`, with intensity `γ`,
centres measured by a Haar measure `m` and radius law `ν`, let `π(α)` be the probability of the
renormalisation event at the scale `α` and `ε(α) = ∫_{[α, ∞)} ρ ^ d ν(dρ)` the tail moment. This
file compares `π` with the probability that the annulus between the spheres of radii `α` and `2 α`
is crossed by a component of the ball union:

`π(α) ≤ P(CrossesAnnulus α) ≤ 21 ^ d π(α / 10) + 21 ^ d γ m(B(0, 10)) ε(α / 10)`.

So when `ε → 0`, the crossing probabilities tend to `0` as the scale grows exactly when `π` does.
The constant `21 ^ d` bounds a net of the sphere of radius `α` at scale `α / 10`.

Percolation crosses every annulus, so it has probability `0` when the crossing probabilities tend
to `0`, whatever the law of the configuration.

## Main results

* `MeasureTheory.Measure.Percolates.crossesAnnulus`: a configuration which percolates crosses the
  annulus at every scale `r > 0`.
* `MeasureTheory.Measure.RenormEvent.crossesAnnulus`: the renormalisation event at the origin
  forces a crossing at the same scale.
* `MeasureTheory.Measure.CrossesAnnulus.exists_renormEvent_or_far_ball`: a crossing at the scale `r`
  forces the renormalisation event at the scale `r / 10` at a point of any `r / 10`-net of the
  sphere of radius `r`, or a ball centred far from that point which comes close to it.
* `TauCeti.Probability.IsPoissonRandomMeasure.renormProb_le_measure_crossesAnnulus`,
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_crossesAnnulus_le`: the two inequalities.
* `TauCeti.booleanLaw_crossesAnnulus`: both inequalities for the Boolean model on `ℝ^d`.
* `MeasureTheory.Measure.measure_percolates_eq_zero_of_tendsto_crossesAnnulus`: no percolation when
  the crossing probabilities tend to `0`.

## References

* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017): Proposition 12.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: Proposition 9.
-/

public section

open Filter MeasureTheory Metric Module Set TauCeti.Probability Topology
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

/-- **The renormalisation event forces a crossing.** If the component of the origin in the union of
`ball 0 r` with the balls centred in `ball 0 (10 * r)` is not contained in `ball 0 (8 * r)`, then
the balls alone cross the annulus at the scale `r`. -/
theorem RenormEvent.crossesAnnulus [LocallyConnectedSpace E] (h : μ.RenormEvent 0 r) :
    μ.CrossesAnnulus r := by
  have hr := h.pos
  rw [renormEvent_iff] at h
  set U := (μ.restrict (ball 0 (10 * r) ×ˢ univ)).ballUnion
  obtain ⟨y, hy, hyr⟩ := not_subset.1 h
  rw [mem_ball_zero_iff, not_lt] at hyr
  have hyU : y ∈ U := (connectedComponentIn_subset _ _ hy).resolve_right fun hb ↦ by
    linarith [mem_ball_zero_iff.1 hb]
  -- The component `C` of `y` in the balls meets `closedBall 0 r`: otherwise it would be the whole
  -- component of the origin, which contains `0`.
  set C := connectedComponentIn U y
  have hyC : y ∈ C := mem_connectedComponentIn hyU
  obtain ⟨x, hxC, hxr⟩ : ∃ x ∈ C, ‖x‖ ≤ r := by
    by_contra! hC
    have hsub : connectedComponentIn (U ∪ ball 0 r) 0 ⊆ C := by
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn_of_inter_closure_subset
        (isOpen_ballUnion _) hy hyU fun z hz ↦ ?_
      refine (connectedComponentIn_subset _ _ hz.1).resolve_right fun hb ↦ ?_
      obtain ⟨w, hwb, hwC⟩ := mem_closure_iff.1 hz.2 _ isOpen_ball hb
      exact (hC w hwC).not_ge (mem_ball_zero_iff.1 hwb).le
    exact (hC 0 (hsub (mem_connectedComponentIn (.inr (mem_ball_self hr))))).not_ge
      (by simpa using hr.le)
  exact (crossesAnnulus_of_isPreconnected isPreconnected_connectedComponentIn
    (connectedComponentIn_subset U y) hxC hyC hxr (by linarith)).mono restrict_le_self

/-- **Localising a crossing.** Let `N` be a set of points such that every point of norm `r` is
within distance `r / 10` of `N`. If the annulus is crossed at the scale `r`, then at some point `k`
of `N` the renormalisation event holds at the scale `r / 10`, or some ball centred at distance at
least `r` from `k` meets `ball k (9 * (r / 10))`. -/
theorem CrossesAnnulus.exists_renormEvent_or_far_ball [NormedSpace ℝ E] (h : μ.CrossesAnnulus r)
    {N : Set E} (hN : ∀ x ∈ sphere (0 : E) r, ∃ k ∈ N, dist x k ≤ r / 10) :
    ∃ k ∈ N, μ.RenormEvent k (r / 10) ∨
      μ {p | 10 * (r / 10) ≤ dist p.1 k ∧ dist p.1 k < 9 * (r / 10) + p.2} ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := crossesAnnulus_iff.1 h
  obtain ⟨k, hk, hak⟩ := hN a (by simpa using ha)
  have hkr : ‖k‖ ≤ r + r / 10 := by
    linarith [norm_le_norm_add_norm_sub a k, dist_eq_norm a k]
  have haU := connectedComponentIn_nonempty_iff.1 ⟨b, hab⟩
  refine ⟨k, hk, or_iff_not_imp_right.2 fun h0 ↦ ?_⟩
  refine renormEvent_of_isPreconnected (P := connectedComponentIn μ.ballUnion a)
    isPreconnected_connectedComponentIn ⟨a, mem_connectedComponentIn haU, mem_closedBall.2 hak⟩
    (fun hs ↦ ?_) fun p hp ↦ ?_
  · have h1 := norm_le_norm_add_norm_sub' b k
    have h2 := mem_ball_iff_norm.1 (hs hab)
    linarith [norm_nonneg a]
  · refine mem_ballUnion_restrict_of_measure_sdiff_eq_zero (connectedComponentIn_subset _ _ hp.1)
      (measure_mono_null ?_ (not_not.1 h0))
    rintro ⟨c, ρ⟩ ⟨hc, hcs⟩
    simp only [mem_prod, mem_ball, mem_univ, and_true, not_lt] at hcs
    have h1 := mem_closedBall.1 hp.2
    have h2 := dist_triangle_left c k p
    simp only [mem_ofPred_eq] at hc ⊢
    exact ⟨hcs, by linarith [dist_nonneg (x := p) (y := k)]⟩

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

/-! ### The two inequalities -/

namespace TauCeti.Probability

open MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0} {ν : Measure ℝ} [SigmaFinite ν]

/-- **The renormalisation probability is at most the crossing probability** at the same scale. -/
theorem IsPoissonRandomMeasure.renormProb_le_measure_crossesAnnulus {E : Type*}
    [SeminormedAddCommGroup E] [LocallyConnectedSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} [SigmaFinite m]
    {N : Ω → Measure (E × ℝ)} (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (α : ℝ) :
    m.renormProb γ ν α ≤ P {ω | (N ω).CrossesAnnulus α} := by
  rw [renormProb_def, ← h.hasLaw_poissonLaw.map_eq,
    map_apply h.measurable (measurableSet_setOf_renormEvent 0 α)]
  exact measure_mono fun _ hω ↦ RenormEvent.crossesAnnulus hω

/-- **The crossing probability is at most a constant times the renormalisation probability** at a
tenth of the scale, up to a term which bounds the contribution of the large balls. -/
theorem IsPoissonRandomMeasure.measure_crossesAnnulus_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (α : ℝ) :
    P {ω | (N ω).CrossesAnnulus α} ≤ 21 ^ finrank ℝ E * m.renormProb γ ν (α / 10) +
      21 ^ finrank ℝ E * γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) (α / 10) := by
  -- A net of the sphere of radius `α`, which is empty for `α < 0` and `{0}` for `α = 0`.
  obtain ⟨K, hcard, hK⟩ : ∃ K : Finset E,
      (K.card : ℝ) ≤ 21 ^ finrank ℝ E ∧ ∀ x ∈ sphere (0 : E) α, ∃ k ∈ K, dist x k ≤ α / 10 := by
    rcases lt_trichotomy α 0 with hα | rfl | hα
    · exact ⟨∅, by simp, by simp [sphere_eq_empty_of_neg hα]⟩
    · exact ⟨{0}, by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 21), by simp⟩
    · have h21 : 1 + 2 * α / (α / 10) = 21 := by
        field_simp
        norm_num
      obtain ⟨K, -, hK⟩ := TauCeti.exists_finset_subset_sphere_forall_dist_le
        (y := (0 : E)) (R := α) hα.le (show 0 < α / 10 by positivity)
      exact ⟨K, by simpa only [h21] using hK⟩
  have hcard' : (K.card : ℝ≥0∞) ≤ 21 ^ finrank ℝ E := by exact_mod_cast hcard
  calc P {ω | (N ω).CrossesAnnulus α}
      ≤ P (⋃ k ∈ K, ({ω | (N ω).RenormEvent k (α / 10)} ∪
          {ω | N ω {p | 10 * (α / 10) ≤ dist p.1 k ∧ dist p.1 k < 9 * (α / 10) + p.2} ≠ 0})) := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨k, hk, hk'⟩ := CrossesAnnulus.exists_renormEvent_or_far_ball hω hK
        exact mem_iUnion₂.2 ⟨k, hk, hk'⟩
    _ ≤ ∑ _k ∈ K, (m.renormProb γ ν (α / 10) +
          γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) (α / 10)) :=
        (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
          (measure_union_le _ _).trans <| add_le_add (h.measure_renormEvent k _).le
            (h.measure_far_ball_ne_zero_le k _)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc _ (γ : ℝ≥0∞), mul_assoc (21 ^ _), ← mul_add]
        gcongr

end TauCeti.Probability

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
  have hle := h.measure_crossesAnnulus_le α
  rw [finrank_euclideanSpace_fin] at hle
  exact ⟨h.renormProb_le_measure_crossesAnnulus α, hle⟩

end TauCeti
