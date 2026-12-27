/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import TauCeti.Probability.Process.SkorokhodSpace.Continuous

/-!
# Asymptotic equicontinuity of random càdlàg paths with a continuous limit in law

Let `X i` be random càdlàg paths on the half-line that converge in distribution, for the J1
topology, to a random path `Z` with almost surely continuous paths. The paths `X i` may jump, but
they are asymptotically equicontinuous in probability on every interval `[0, T]`: for all
`ε, η > 0` there is a `δ > 0` such that, eventually, with probability at least `1 - η` the path
`X i` moves by less than `ε` between any two times of `[0, T]` at distance less than `δ`
(`MeasureTheory.TendstoInDistribution.cadlag_exists_eventually_measure_exists_le_edist_le`).

Consequently the increments of `X i` between any two random times with values in `[0, T]`, for one
`T` that does not depend on `i`, tend to `0` in probability when the distance of these times does
(`MeasureTheory.TendstoInDistribution.tendstoInProbability_dist_cadlag_apply`). The random times are
arbitrary functions, not necessarily measurable or stopping times. This gives the necessity of
Aldous's condition for convergence in law to a continuous limit.

Continuity of the limit cannot be dropped: a constant sequence of paths with a jump at time `1/2`
converges, and its increments between two times approaching `1/2` from both sides do not tend to
`0`.

## References

* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340, Corollary 1,
  p. 336, for the increments after stopping times.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Theorem 7.3,
  for the modulus of continuity of random continuous paths.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.TendstoInDistribution

open TauCeti

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- **Asymptotic equicontinuity in probability.** If random càdlàg paths `X i` converge in
distribution to `Z`, with almost surely continuous paths, then for every horizon `T` and all
`ε, η > 0` there is a `δ > 0` such that, eventually, the probability that `X i` moves by at least
`ε` between two times of `[0, T]` at distance less than `δ` is at most `η`. This event need not be
measurable; its probability is an outer measure. -/
theorem cadlag_exists_eventually_measure_exists_le_edist_le {E : Type*} [PseudoEMetricSpace E]
    {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E} (h : TendstoInDistribution X l Z μ μ')
    (hZ : ∀ᵐ ω ∂μ', Continuous (Z ω)) (T : ℝ≥0) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l,
      μ i {ω | ∃ s ≤ T, ∃ t ≤ T, dist s t < δ ∧ ε ≤ edist (X i ω s) (X i ω t)} ≤ η := by
  let A (δ : ℝ≥0) : Set (Cadlag E) :=
    {x | ∃ s ≤ T, ∃ t ≤ T, dist s t < δ ∧ ε ≤ edist (x s) (x t)}
  have hA : Monotone A := fun δ δ' hδ x ⟨s, hs, t, ht, hst, hle⟩ ↦
    ⟨s, hs, t, ht, hst.trans_le (NNReal.coe_le_coe.2 hδ), hle⟩
  -- A continuous path is in the closure of `A δ` only for `δ` bounded away from `0`.
  have hnull : μ'.map Z (⋂ δ > 0, closure (A δ)) = 0 := by
    refine measure_mono_null (t := {x | Continuous x}ᶜ) (fun x hx hxc ↦ ?_)
      ((ae_map_iff h.aemeasurable_limit Cadlag.isClosed_setOf_continuous.measurableSet).2 hZ)
    obtain ⟨δ, hδ, hev⟩ := hxc.cadlag_exists_eventually_forall_edist_lt T hε
    obtain ⟨y, ⟨s, hs, t, ht, hst, hle⟩, hy⟩ :=
      ((mem_closure_iff_frequently.1 (mem_iInter₂.1 hx δ hδ)).and_eventually hev).exists
    exact (hy s hs t ht hst).not_ge hle
  have hlim := tendsto_measure_biInter_gt (μ := μ'.map Z) (s := fun δ ↦ closure (A δ))
    (fun _ _ ↦ isClosed_closure.nullMeasurableSet) (fun _ _ _ hij ↦ closure_mono (hA hij))
    ⟨1, one_pos, measure_ne_top _ _⟩
  rw [hnull] at hlim
  obtain ⟨δ, hδη, hδ⟩ := ((hlim.eventually_lt_const hη).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  have hclosed : limsup (fun i ↦ (μ i).map (X i) (closure (A δ))) l ≤ μ'.map Z (closure (A δ)) := by
    simpa only [Measure.coe_toProbabilityMeasure] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
        (isClosed_closure (s := A δ))
  filter_upwards [eventually_lt_of_limsup_lt (hclosed.trans_lt hδη)] with i hi
  calc μ i (X i ⁻¹' A δ) ≤ μ i (X i ⁻¹' closure (A δ)) :=
        measure_mono (preimage_mono subset_closure)
    _ ≤ (μ i).map (X i) (closure (A δ)) := Measure.le_map_apply (h.forall_aemeasurable i) _
    _ ≤ η := hi.le

/-- **Increments between close random times vanish at continuous limits.** If random càdlàg paths
`X i` converge in distribution to `Z`, with almost surely continuous paths, and `σ i`, `τ i` are
random times with values in `[0, T]` whose distance tends to `0` in probability, then the increments
of `X i` between `σ i` and `τ i` tend to `0` in probability. The random times need not be stopping
times. -/
theorem tendstoInProbability_dist_cadlag_apply {E : Type*} [PseudoMetricSpace E]
    {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E} (h : TendstoInDistribution X l Z μ μ')
    (hZ : ∀ᵐ ω ∂μ', Continuous (Z ω)) {T : ℝ≥0} {σ τ : ∀ i, Ω i → ℝ≥0}
    (hσ : ∀ i ω, σ i ω ≤ T) (hτ : ∀ i ω, τ i ω ≤ T)
    (hστ : TendstoInProbability μ (fun i ω ↦ dist (σ i ω) (τ i ω)) l 0) :
    TendstoInProbability μ (fun i ω ↦ dist (X i ω (σ i ω)) (X i ω (τ i ω))) l 0 := by
  simp only [tendstoInProbability_iff_dist, dist_zero_right, Real.norm_eq_abs, abs_dist] at hστ ⊢
  refine fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨δ, hδ, hev⟩ := h.cadlag_exists_eventually_measure_exists_le_edist_le hZ T
    (ENNReal.ofReal_pos.2 hε) (ENNReal.half_pos hη.ne')
  filter_upwards [hev, ENNReal.tendsto_nhds_zero.1 (hστ δ (NNReal.coe_pos.2 hδ)) _
    (ENNReal.half_pos hη.ne')] with i hi hi'
  calc μ i {ω | ε ≤ dist (X i ω (σ i ω)) (X i ω (τ i ω))}
      ≤ μ i ({ω | ∃ s ≤ T, ∃ t ≤ T, dist s t < δ ∧
          ENNReal.ofReal ε ≤ edist (X i ω s) (X i ω t)} ∪ {ω | δ ≤ dist (σ i ω) (τ i ω)}) := by
        refine measure_mono fun ω hω ↦ (lt_or_ge (dist (σ i ω) (τ i ω)) δ).imp_left fun hlt ↦ ?_
        exact ⟨_, hσ i ω, _, hτ i ω, hlt, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hω⟩
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add hi hi')
    _ = η := ENNReal.add_halves η

end MeasureTheory.TendstoInDistribution
