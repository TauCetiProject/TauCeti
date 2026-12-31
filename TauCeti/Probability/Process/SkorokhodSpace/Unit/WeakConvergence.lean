/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Process.SkorokhodSpace.FixedJumps
import TauCeti.Probability.Process.SkorokhodSpace.Separable
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Measurable

/-!
# Convergence in law of càdlàg paths through restrictions to bounded intervals

Let `E` be a second countable state space. For the J1 topology, laws `P i` of càdlàg paths on the
half-line converge weakly to `Q` exactly when their images under the rescaled restriction
`TauCeti.Cadlag.restrictUnit t` to `[0, t]` converge weakly to that of `Q`, for every `t > 0` at
which `Q`-almost every path is continuous
(`TauCeti.Cadlag.tendsto_iff_tendsto_map_restrictUnit`). This reduces limit theorems for random
paths on `[0, ∞)` to the unit interval. No tightness is assumed, and `E` need not be complete.

Conversely, the convergence of the restrictions for arbitrarily large times `t` is enough to deduce
that of the laws. In the direct implication, the continuity hypothesis cannot be dropped: the point
masses at `1_{[0, 1 - 1/n)}` converge to that at `1_{[0, 1)}`, but their restrictions to `[0, 1]` do
not converge to that of the limit.

The proof of the converse stops the paths at `t`. The stopped path is a continuous function of the
restriction to `[0, t]`, and it is at distance at most `e^{-t}` from the original path, for the
distance `TauCeti.Cadlag.j1EDist`. Since this bound does not depend on the path, the laws of the
paths converge as soon as those of the stopped paths do, for arbitrarily large `t`.

## Main declarations

* `Filter.Frequently.cadlag_tendsto_of_tendsto_map_stop` and
  `Filter.Frequently.cadlag_tendsto_of_tendsto_map_restrictUnit`: weak convergence of laws, from
  that of the laws of the stopped paths, or of the restrictions, for arbitrarily large times.
* `TauCeti.Cadlag.tendsto_iff_tendsto_map_restrictUnit`: weak convergence of laws is weak
  convergence of the laws of the restrictions.
* `Filter.Frequently.cadlag_tendstoInDistribution_of_restrictUnit` and
  `AEMeasurable.cadlag_tendstoInDistribution_iff_restrictUnit`: the same statements for random
  paths, which may be defined on different probability spaces.
* `MeasureTheory.TendstoInDistribution.cadlag_restrictUnit`: convergence in distribution of random
  paths passes to the restrictions to `[0, t]`, if the limit is almost surely continuous at `t`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 16.7, p. 174, for real paths.
-/

public section

open Filter Function MeasureTheory
open scoped NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*} [PseudoEMetricSpace E] [SecondCountableTopology E] {L : Filter ι}

section Laws

variable {P : ι → ProbabilityMeasure (Cadlag E)} {Q : ProbabilityMeasure (Cadlag E)}

/-- Weak convergence of laws of càdlàg paths follows from that of the laws of the paths stopped at
arbitrarily large times. -/
theorem _root_.Filter.Frequently.cadlag_tendsto_of_tendsto_map_stop
    (h : ∃ᶠ s in atTop, Tendsto (fun i ↦ (P i).map (stop s)) L (𝓝 (Q.map (stop s)))) :
    Tendsto P L (𝓝 Q) := by
  borelize E
  -- A pseudometric whose topology is, by definition, the J1 topology.
  let := j1PseudoEMetricSpace (E := E)
  let : PseudoMetricSpace (Cadlag E) := PseudoEMetricSpace.toPseudoMetricSpace fun x y ↦ by
    rw [edist_j1PseudoEMetricSpace]
    exact ((j1EDist_le_one x y).trans_lt ENNReal.one_lt_top).ne
  have hdist (s : ℝ≥0) (x : Cadlag E) : dist x (stop s x) ≤ Real.exp (-s) := by
    rw [← edist_le_ofReal (Real.exp_pos _).le, edist_j1PseudoEMetricSpace]
    exact j1EDist_stop_le s x
  have hexp : Tendsto (fun s : ℝ≥0 ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hQ : TendstoInDistribution (fun s ↦ stop s) atTop id
      (fun _ ↦ (Q : Measure (Cadlag E))) (Q : Measure (Cadlag E)) :=
    tendstoInDistribution_of_ae_tendsto (fun s ↦ (measurable_stop s).aemeasurable) aemeasurable_id
      (ae_of_all _ tendsto_stop_atTop)
  have hP : TendstoInDistribution (fun _ ↦ id) L id (fun i ↦ (P i : Measure (Cadlag E)))
      (Q : Measure (Cadlag E)) := by
    refine hQ.of_tendsto_limsup_measure_dist (X := fun s _ ↦ stop s) (fun _ ↦ aemeasurable_id)
      (h.mono fun s hs ↦ ⟨fun _ ↦ (measurable_stop s).aemeasurable,
        (measurable_stop s).aemeasurable, by simpa using hs⟩) fun ε hε ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hexp.eventually_lt_const hε] with s hs
    have hlt (x : Cadlag E) : dist x (stop s x) < ε := (hdist s x).trans_lt hs
    simp [not_le.2 (hlt _)]
  simpa using hP.tendsto

/-- Weak convergence of laws of càdlàg paths follows from that of the laws of the rescaled
restrictions to `[0, t]`, for arbitrarily large times `t`. -/
theorem _root_.Filter.Frequently.cadlag_tendsto_of_tendsto_map_restrictUnit
    (h : ∃ᶠ t in atTop, Tendsto (fun i ↦ (P i).map (restrictUnit t)) L
      (𝓝 (Q.map (restrictUnit t)))) :
    Tendsto P L (𝓝 Q) := by
  refine Filter.Frequently.cadlag_tendsto_of_tendsto_map_stop (h.mono fun t ht ↦ ?_)
  obtain ⟨c, hc, hct⟩ := exists_continuous_comp_restrictUnit_eq_stop (E := E) t
  have hmap (R : ProbabilityMeasure (Cadlag E)) :
      (R.map (restrictUnit t)).map c = R.map (stop t) := by
    simpa [hct] using Measure.toProbabilityMeasure_map_map (μ := (R : Measure (Cadlag E)))
      hc.measurable.aemeasurable (measurable_restrictUnit t).aemeasurable
  simpa only [hmap, comp_def] using ((ProbabilityMeasure.continuous_map hc).tendsto _).comp ht

/-- **Convergence in law through restrictions** (Billingsley, Theorem 16.7). Laws `P i` of càdlàg
paths converge weakly to `Q` exactly when, for every time `t > 0` at which `Q`-almost every path is
continuous, their images under the rescaled restriction to `[0, t]` converge weakly to that of
`Q`. -/
theorem tendsto_iff_tendsto_map_restrictUnit :
    Tendsto P L (𝓝 Q) ↔ ∀ t, 0 < t → (∀ᵐ x : Cadlag E ∂(Q : Measure (Cadlag E)), ContinuousAt x t) →
      Tendsto (fun i ↦ (P i).map (restrictUnit t)) L (𝓝 (Q.map (restrictUnit t))) := by
  refine ⟨fun h t _ ht ↦ ?_, fun h ↦ ?_⟩
  · -- The weak topology is first countable, so the mapping theorem applies along `𝓝 Q`.
    have hQ : Tendsto (fun R : ProbabilityMeasure (Cadlag E) ↦ R.map (restrictUnit t)) (𝓝 Q)
        (𝓝 (Q.map (restrictUnit t))) :=
      ProbabilityMeasure.tendsto_map_of_ae_continuousAt tendsto_id
        (fun _ ↦ (measurable_restrictUnit t).aemeasurable)
        (ht.mono fun _ hx ↦ continuousAt_restrictUnit hx)
    exact hQ.comp h
  · refine Filter.Frequently.cadlag_tendsto_of_tendsto_map_restrictUnit
      (frequently_atTop.2 fun T ↦ ?_)
    obtain ⟨t, ht, hTt⟩ := (dense_setOf_ae_continuousAt (Q : Measure (Cadlag E))).exists_gt T
    exact ⟨t, hTt.le, h t (pos_of_gt hTt) ht⟩

end Laws

section RandomPaths

variable {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E}

/-- Convergence in distribution of random càdlàg paths follows from that of their rescaled
restrictions to `[0, t]`, for arbitrarily large times `t`. -/
theorem _root_.Filter.Frequently.cadlag_tendstoInDistribution_of_restrictUnit
    (h : ∃ᶠ t in atTop, TendstoInDistribution (fun i ↦ restrictUnit t ∘ X i) L
      (restrictUnit t ∘ Z) μ μ') :
    TendstoInDistribution X L Z μ μ' := by
  have hX (i : ι) : AEMeasurable (X i) (μ i) :=
    (h.mono fun _ ht ↦ ht.forall_aemeasurable i).aemeasurable_cadlag_of_restrictUnit
  have hZ : AEMeasurable Z μ' :=
    (h.mono fun _ ht ↦ ht.aemeasurable_limit).aemeasurable_cadlag_of_restrictUnit
  exact ⟨hX, hZ, Filter.Frequently.cadlag_tendsto_of_tendsto_map_restrictUnit <| h.mono fun t ↦
    (tendstoInDistribution_comp_iff_tendsto_map hX hZ
      (fun _ ↦ (measurable_restrictUnit t).aemeasurable)
      (measurable_restrictUnit t).aemeasurable).1⟩

/-- If random càdlàg paths converge in distribution for the J1 topology, so do their rescaled
restrictions to `[0, t]`, provided that the limit is almost surely continuous at `t`. For `t = 0`
this always holds, and the restrictions are the constant paths at the initial values. -/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlag_restrictUnit
    (h : TendstoInDistribution X L Z μ μ') {t : ℝ≥0} (ht : ∀ᵐ ω ∂μ', ContinuousAt (Z ω) t) :
    TendstoInDistribution (fun i ω ↦ restrictUnit t (X i ω)) L (fun ω ↦ restrictUnit t (Z ω))
      μ μ' :=
  h.comp_of_ae_continuousAt (fun _ ↦ (measurable_restrictUnit t).aemeasurable) <|
    ((ae_map_iff h.aemeasurable_limit (measurableSet_setOf_continuousAt t)).2 ht).mono
      fun _ ↦ continuousAt_restrictUnit

/-- **Convergence in distribution through restrictions** (Billingsley, Theorem 16.7). If `Z` is
almost everywhere measurable, then random càdlàg paths `X i` converge in distribution to `Z` exactly
when, for every time `t > 0` at which `Z` is almost surely continuous, their rescaled restrictions
to `[0, t]` converge in distribution to that of `Z`. -/
theorem _root_.AEMeasurable.cadlag_tendstoInDistribution_iff_restrictUnit
    (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X L Z μ μ' ↔ ∀ t, 0 < t → (∀ᵐ ω ∂μ', ContinuousAt (Z ω) t) →
      TendstoInDistribution (fun i ↦ restrictUnit t ∘ X i) L (restrictUnit t ∘ Z) μ μ' := by
  refine ⟨fun h t _ ht ↦ h.cadlag_restrictUnit ht, fun h ↦ ?_⟩
  refine Filter.Frequently.cadlag_tendstoInDistribution_of_restrictUnit
    (frequently_atTop.2 fun T ↦ ?_)
  obtain ⟨t, ht, hTt⟩ := (dense_setOf_ae_continuousAt (μ'.map Z)).exists_gt T
  exact ⟨t, hTt.le, h t (pos_of_gt hTt)
    ((ae_map_iff hZ (measurableSet_setOf_continuousAt t)).1 ht)⟩

end RandomPaths

end TauCeti.Cadlag
