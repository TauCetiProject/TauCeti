/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Topology.ContinuousMap.Stopped
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.MeasureTheory.Constructions.BorelSpace.StoppedPath
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky

/-!
# Convergence in distribution of paths from their stopped paths

Let `X i` be random continuous paths on `[0, 1]`. If, for every `a < 1`, the path `X i` stopped at
`a` converges in distribution to `Z` stopped at `a`, the paths `X i` need not converge: they can
oscillate in shorter and shorter time intervals before the time `1`. This file shows that they
converge to `Z` as soon as the reversed paths are controlled near the time `0`. It is enough that
some random paths `Y i`, which vary at least as much as the reversal of `X i`, converge in
distribution when stopped at one time `δ > 0`; the limit of these stopped paths is arbitrary.

This applies when the law of `X i` is invariant under a reversal of time, for `Y i` the reversed
path: the assumption on `Y i` is then a case of the one on `X i`. It avoids a proof of tightness.

## Main results

* `MeasureTheory.TendstoInDistribution.of_forall_stopAt_of_dist_symm_le`: convergence in
  distribution of the whole paths.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 3.2,
  for the approximation of `X i` by stopped paths.
* T. M. Liggett, *An invariance principle for conditioned sums of independent random variables*,
  J. Math. Mech. **18** (1968), 559–570, for conditioned random walks, which this result is meant
  for.
-/

public section

open Filter MeasureTheory Topology unitInterval

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace C(I, E)] [BorelSpace C(I, E)]
  [PseudoMetricSpace F] [MeasurableSpace C(I, F)] [BorelSpace C(I, F)]

/-- The variation of a path before time `1 - a` tends to `0` in probability as `a < 1` tends
to `1`. -/
private theorem tendsto_measure_le_dist_stopAt_symm_const (ρ : Measure C(I, E)) [IsFiniteMeasure ρ]
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a ↦ ρ {f | ε ≤ dist (TauCeti.stopAt (σ a) f) (.const I (f (σ a)))})
      (𝓝[<] 1) (𝓝 0) := by
  have hdist (f : C(I, E)) :
      Tendsto (fun a ↦ dist (TauCeti.stopAt (σ a) f) (.const I (f (σ a)))) (𝓝 1) (𝓝 0) := by
    have hcont : Continuous fun a ↦ dist (TauCeti.stopAt (σ a) f) (.const I (f (σ a))) :=
      TauCeti.continuous_dist_stopAt_const.comp (continuous_symm.prodMk continuous_const)
    simpa using hcont.tendsto 1
  rw [← measure_empty (μ := ρ)]
  refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ ρ
    (fun a ↦ (isClosed_le continuous_const (TauCeti.continuous_dist_stopAt_const.comp
      (Continuous.prodMk_right (σ a)))).measurableSet) fun f ↦ ?_
  filter_upwards [((hdist f).mono_left nhdsWithin_le_nhds).eventually_lt_const hε] with a ha
  simpa using ha

namespace MeasureTheory

/-- **Convergence in distribution of paths from their stopped paths.** Let `X i` and `Z` be random
continuous paths on `[0, 1]` in a pseudometric space such that, for every `a < 1`, the path `X i`
stopped at `a` converges in distribution to `Z` stopped at `a`. Suppose moreover that some random
paths `Y i` vary at least as much as the reversed paths, `dist (X i (1 - s)) (X i (1 - t)) ≤ dist (Y
i s) (Y i t)` for all `s` and `t`, almost surely for `i` large enough along the filter, and that `Y
i` stopped at some time `δ > 0` converges in distribution, to any limit. Then `X i` converges in
distribution to `Z`. -/
theorem TendstoInDistribution.of_forall_stopAt_of_dist_symm_le {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] [MeasurableSpace Ω''] {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    {X : ∀ i, Ω i → C(I, E)} {Y : ∀ i, Ω i → C(I, F)} {Z : Ω' → C(I, E)}
    {Z' : Ω'' → C(I, F)} {δ : I} (hδ : 0 < δ)
    (hX : ∀ a < 1, TendstoInDistribution (fun i ω ↦ TauCeti.stopAt a (X i ω)) l
      (fun ω ↦ TauCeti.stopAt a (Z ω)) μ μ')
    (hY : TendstoInDistribution (fun i ω ↦ TauCeti.stopAt δ (Y i ω)) l Z' μ μ'')
    (hXY : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ∀ s t,
      dist (X i ω (σ s)) (X i ω (σ t)) ≤ dist (Y i ω s) (Y i ω t)) :
    TendstoInDistribution X l Z μ μ' := by
  have hZ : AEMeasurable Z μ' := TauCeti.aemeasurable_iff_forall_aemeasurable_stopAt.2
    fun a ha ↦ (hX a ha).aemeasurable_limit
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hWZ : TendstoInDistribution (fun a ω ↦ TauCeti.stopAt a (Z ω)) (𝓝[<] 1) Z
      (fun _ ↦ μ') μ' :=
    tendstoInDistribution_of_ae_tendsto
      (fun a ↦ (TauCeti.continuous_stopAt a).measurable.comp_aemeasurable hZ) hZ
      (.of_forall fun ω ↦ (TauCeti.tendsto_stopAt_nhds_one (Z ω)).mono_left nhdsWithin_le_nhds)
  refine hWZ.of_tendsto_limsup_measure_dist
    (fun i ↦ TauCeti.aemeasurable_iff_forall_aemeasurable_stopAt.2
      fun a ha ↦ (hX a ha).forall_aemeasurable i)
    (eventually_mem_nhdsWithin.mono hX).frequently fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_le_dist_stopAt_symm_const (μ''.map Z') hε) (.of_forall fun _ ↦ zero_le) ?_
  have hσ : ∀ᶠ a : I in 𝓝[<] 1, σ a ≤ δ := by
    have : Tendsto σ (𝓝[<] 1) (𝓝 0) := by
      simpa using (continuous_symm.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (this.eventually_lt_const hδ).mono fun _ ↦ le_of_lt
  filter_upwards [hσ] with a ha
  set A : Set C(I, F) := {f | ε ≤ dist (TauCeti.stopAt (σ a) f) (.const I (f (σ a)))}
  have hA : IsClosed A := isClosed_le continuous_const
    (TauCeti.continuous_dist_stopAt_const.comp (Continuous.prodMk_right (σ a)))
  refine le_trans (limsup_le_limsup ?_) (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    hY.tendsto hA)
  filter_upwards [hXY] with i hi
  -- The part of `X i` after time `a` varies at most as much as `Y i` before time `1 - a ≤ δ`.
  rw [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable (hY.forall_aemeasurable i) hA.measurableSet]
  refine measure_mono_ae ?_
  filter_upwards [hi] with ω hω hε
  have := hε.trans (TauCeti.dist_stopAt_le_of_dist_symm_le hω a)
  simpa [A, ha] using this

end MeasureTheory
