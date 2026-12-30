/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Inequality
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Annulus crossings and the renormalisation probability

Let `E` be a real normed space of finite dimension `d` with an additive Haar measure `m`, and
consider the Poisson Boolean model of intensity `γ` and radius law `ν`, whose centres are measured
by `m`. Write `π(α)` for the renormalisation probability `m.renormProb γ ν α`, `ε(α)` for the tail
moment `ν.radiusTail d α`, and `S(r) ↔ S(2 r)` for the event that a point of norm `r` and a point
of norm `2 r` lie in one connected component of the union of the balls. This file compares the
two ways of measuring the size of the clusters at a large scale:

* `π(α) ≤ P(S(α) ↔ S(2 α))`;
* `P(S(10 α) ↔ S(20 α)) ≤ 21 ^ d (π(α) + γ m(B(0, 10)) ε(α))`.

The factor `21 ^ d` bounds the number of points of a net of the sphere of radius `10 α` at scale
`α`. When the tail moment tends to `0`, as it does when `ν` has a finite moment of order `d`, the
two bounds show that the crossing probabilities tend to `0` exactly when `π` does. So the
annulus-subcritical intensities `TauCeti.annulusSubcriticalSet d ν` are the positive intensities
at which `π` tends to `0`, which is the form in which the renormalisation inequality controls them.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.renormProb_le_measure_crossesAnnulus`: the lower
  bound on the crossing probability.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_crossesAnnulus_le`: the upper bound.
* `TauCeti.booleanLaw_setOf_crossesAnnulus_le`: the upper bound for the model on `ℝ^d`, at the scale
  of the crossing.
* `TauCeti.tendsto_renormProb_of_mem_annulusSubcriticalSet`: at an annulus-subcritical intensity
  the renormalisation probability tends to `0`.
* `TauCeti.mem_annulusSubcriticalSet_iff_tendsto_renormProb`: when the tail moment tends to `0`, a
  positive intensity is annulus-subcritical exactly when the renormalisation probability tends to
  `0`.

## References

* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017): Proposition 12.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: Proposition 9.
-/

public section

open MeasureTheory Measure Metric Module Set Filter Topology TauCeti.Probability

open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {γ : ℝ≥0} {ν : Measure ℝ} [SigmaFinite ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A renormalisation event crosses an annulus.** In a Poisson Boolean model, the renormalisation
probability `π(α)` is at most the probability that a point of norm `α` and a point of norm `2 * α`
lie in one component of the union of the balls. -/
theorem IsPoissonRandomMeasure.renormProb_le_measure_crossesAnnulus {E : Type*}
    [SeminormedAddCommGroup E] [LocallyConnectedSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {m : Measure E} [SigmaFinite m]
    {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (α : ℝ) :
    m.renormProb γ ν α ≤ P {ω | (N ω).CrossesAnnulus α} := by
  rw [renormProb_def, ← h.hasLaw_poissonLaw.measure_eq (measurableSet_setOf_renormEvent 0 α)]
  exact measure_mono fun ω hω ↦ RenormEvent.crossesAnnulus hω

/-- **A crossing of an annulus is unlikely when renormalisation events are.** In a Poisson Boolean
model, the probability that a point of norm `10 * α` and a point of norm `20 * α` lie in one
component of the union of the balls is at most `21 ^ d (π(α) + γ m(B(0, 10)) ε(α))`. -/
theorem IsPoissonRandomMeasure.measure_crossesAnnulus_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (α : ℝ) :
    P {ω | (N ω).CrossesAnnulus (10 * α)} ≤ 21 ^ finrank ℝ E *
      (m.renormProb γ ν α + γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) α) := by
  -- At most `21 ^ d` points within distance `α` of every point of the sphere of radius `10 * α`.
  obtain ⟨K, -, hKcard, hK⟩ :=
    TauCeti.exists_finset_subset_sphere_natCast_mul_forall_dist_le (c := 10) (by norm_num) (0 : E) α
  norm_num only [Nat.cast_ofNat] at hKcard hK
  calc P {ω | (N ω).CrossesAnnulus (10 * α)}
      ≤ P (⋃ k ∈ K, ({ω | (N ω).RenormEvent k α} ∪
          {ω | N ω {p | 10 * α ≤ dist p.1 k ∧ dist p.1 k < 9 * α + p.2} ≠ 0})) := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨k, hk, hk'⟩ := CrossesAnnulus.exists_renormEvent_or_measure_ne_zero hω
          (N := (K : Set E)) hK
        exact mem_iUnion₂.2 ⟨k, hk, hk'⟩
    _ ≤ ∑ k ∈ K, (P {ω | (N ω).RenormEvent k α} +
          P {ω | N ω {p | 10 * α ≤ dist p.1 k ∧ dist p.1 k < 9 * α + p.2} ≠ 0}) :=
        (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measure_union_le _ _)
    _ ≤ ∑ _k ∈ K, (m.renormProb γ ν α + γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) α) :=
        Finset.sum_le_sum fun k _ ↦
          add_le_add (h.measure_renormEvent k α).le (h.measure_far_ball_ne_zero_le k α)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast hKcard

end TauCeti.Probability

namespace TauCeti

variable {d : ℕ} {γ : ℝ≥0} {ν : Measure ℝ} [SigmaFinite ν]

variable (d γ ν) in
/-- **The upper bound at the scale of the crossing**, for the Boolean model on `ℝ^d`: the
probability of crossing the annulus between the spheres of radii `α` and `2 * α` is at most
`21 ^ d (π(α / 10) + γ λ_d(B(0, 10)) ε(α / 10))`. -/
theorem booleanLaw_setOf_crossesAnnulus_le (α : ℝ) :
    booleanLaw d γ ν {μ | μ.CrossesAnnulus α} ≤
      21 ^ d * ((volume : Measure (EuclideanSpace ℝ (Fin d))).renormProb γ ν (α / 10) +
        γ * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 10) * ν.radiusTail d (α / 10)) := by
  have := (isPoissonRandomMeasure_booleanLaw d γ ν).measure_crossesAnnulus_le (α / 10)
  rwa [mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0), finrank_euclideanSpace_fin] at this

/-- At an annulus-subcritical intensity the renormalisation probability tends to `0` at large
scales. -/
theorem tendsto_renormProb_of_mem_annulusSubcriticalSet (hγ : γ ∈ annulusSubcriticalSet d ν) :
    Tendsto ((volume : Measure (EuclideanSpace ℝ (Fin d))).renormProb γ ν) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (mem_annulusSubcriticalSet_iff.1 hγ).2 (fun _ ↦ zero_le) fun α ↦
    (isPoissonRandomMeasure_booleanLaw d γ ν).renormProb_le_measure_crossesAnnulus α

/-- **Annulus-subcritical intensities and renormalisation.** When the tail moment of order `d` of
the radius law tends to `0`, a positive intensity is annulus-subcritical exactly when the
renormalisation probability tends to `0` at large scales. -/
theorem mem_annulusSubcriticalSet_iff_tendsto_renormProb
    (hε : Tendsto (ν.radiusTail d) atTop (𝓝 0)) :
    γ ∈ annulusSubcriticalSet d ν ↔ 0 < γ ∧
      Tendsto ((volume : Measure (EuclideanSpace ℝ (Fin d))).renormProb γ ν) atTop (𝓝 0) := by
  refine ⟨fun hγ ↦ ⟨(mem_annulusSubcriticalSet_iff.1 hγ).1,
    tendsto_renormProb_of_mem_annulusSubcriticalSet hγ⟩, fun ⟨hγ, hπ⟩ ↦
    mem_annulusSubcriticalSet_iff.2 ⟨hγ, ?_⟩⟩
  -- The crossing probability at the scale `r` is bounded through `π` and `ε` at the scale `r / 10`.
  have hdiv : Tendsto (fun r : ℝ ↦ r / 10) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hbound : Tendsto (fun r : ℝ ↦ 21 ^ d *
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).renormProb γ ν (r / 10) +
        γ * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 10) * ν.radiusTail d (r / 10)))
      atTop (𝓝 0) := by
    have hfin : (γ : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 10) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne
    simpa using ENNReal.Tendsto.const_mul
      ((hπ.comp hdiv).add (ENNReal.Tendsto.const_mul (hε.comp hdiv) (.inr hfin)))
      (.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ ↦ zero_le)
    (booleanLaw_setOf_crossesAnnulus_le d γ ν)

end TauCeti
