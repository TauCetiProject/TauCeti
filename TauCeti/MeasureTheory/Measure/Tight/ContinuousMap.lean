/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Topology.ContinuousMap.Ascoli
public import TauCeti.Topology.ContinuousMap.Stopped
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Tightness of laws on a space of continuous curves

Let `α` be a compact pseudometric space, for instance a compact time interval `[0, T]`, and let
`X` be a complete metric space. This file characterizes the tight sets of measures on the space
`C(α, X)` of continuous curves, with its compact-open (equivalently, uniform) topology. A set `S`
of measures on `C(α, X)` is tight exactly when

* its time marginals are tight: for every `t` in a dense set `D ⊆ α`, the laws of the evaluation
  `γ ↦ γ t` under the members of `S` form a tight set of measures on `X`; and
* it satisfies a uniform modulus of continuity in probability: for all `η, ε > 0` there is
  `δ > 0` such that, for every `P ∈ S`, the curves `γ` having two times `s, t` with
  `dist s t < δ` and `η ≤ dist (γ s) (γ t)` have `P`-measure at most `ε`.

The sufficiency result also holds for a Lindelöf pseudometric domain `α`, for instance `ℝ`,
and a complete pseudometric target `X`, with the compact-open topology on `C(α, X)`.
Compactness of `α` is needed for the converse.

For compact `α`, random curves in `C(α, X)` converging in distribution along any filter satisfy the
same modulus condition eventually along the filter, whether or not their laws are tight.

This is the tightness criterion used to extract limits of laws of random curves, for instance in
the superposition principle for absolutely continuous curves of probability measures. The
sufficiency of the two conditions is proved by intersecting countably many events of large
measure, each controlling either the oscillation of the curves at one scale or their position at
one time of a countable dense subset of `D`. The resulting set of curves is equicontinuous with
values in a compact set at each of these times, so it has compact closure by the Arzelà–Ascoli
theorem `ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded`. Completeness of `X`
is what turns total boundedness of the values at the remaining times into compactness; the
modulus condition is stated for arbitrary sets of curves, with no measurability requirement,
because measures are outer measures.

Without a hypothesis on the time marginals the modulus condition is not enough when `X` is not
proper: the Dirac masses at the curves `t • eₙ` of
`TauCeti.exists_lipschitzWith_one_not_isCompact_closure_range` satisfy it, since all these curves
are `1`-Lipschitz, but they do not form a tight set.

## Main results

* `TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus`: tight time marginals on a dense
  set of times and a uniform modulus of continuity in probability give tightness.
* `MeasureTheory.IsTightMeasureSet.exists_measure_continuity_modulus_le`: conversely, a tight set
  of measures on `C(α, X)` satisfies the uniform modulus of continuity in probability.
* `MeasureTheory.IsTightMeasureSet.exists_measure_lt_norm_or_continuity_modulus_le`: for curves in a
  normed group, the same bound together with a bound for the norm.
* `MeasureTheory.IsTightMeasureSet.tendstoInProbability_of_norm_le_of_dist_lt`: to prove
  convergence in probability, one may work with curves of a tight family which are bounded and have
  a given modulus of continuity.
* `MeasureTheory.IsTightMeasureSet.tendstoInProbability_dist_of_forall_stopAt`: two families of
  random paths on `[0, 1]` with tight laws are uniformly close in probability if they are so before
  every time `a < 1`.
* `TauCeti.isTightMeasureSet_iff_map_eval_and_continuity_modulus`: the characterization.
* `MeasureTheory.TendstoInDistribution.exists_eventually_measure_continuity_modulus_le`: for
  compact `α`, random curves in `C(α, X)` converging in distribution satisfy the modulus condition
  eventually along the index filter.
* `TauCeti.isTightMeasureSet_iff_map_stopAt_and_map_stopAt_comp_symm`: for paths on `[0, 1]` and
  `a ≥ 1/2`, tightness can be checked on the windows `[0, a]` and `[1 - a, 1]`.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley 1999, Theorem 7.3, the
  case of real-valued curves on `[0, 1]`, where tightness of the marginal at the single time `0`
  suffices.
-/

public section

open ContinuousMap Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal unitInterval

variable {α X : Type*} [PseudoMetricSpace α] [PseudoMetricSpace X]
  [MeasurableSpace C(α, X)] {S : Set (Measure C(α, X))}

/-- **A tight set of laws of curves has a uniform modulus of continuity in probability.** If `S`
is a tight set of measures on `C(α, X)`, then for all `η, ε > 0` there is `δ > 0` such that, for
every `P ∈ S`, the curves with two times closer than `δ` at which their values are at least `η`
apart have `P`-measure at most `ε`. -/
theorem MeasureTheory.IsTightMeasureSet.exists_measure_continuity_modulus_le
    [CompactSpace α] (hS : IsTightMeasureSet S) :
    ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S,
      P {γ | ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ≤ ε := by
  intro η hη ε hε
  obtain ⟨K, hK, hKS⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS ε hε
  -- A compact set of curves is uniformly equicontinuous, so it misses the bad event.
  obtain ⟨δ, hδ, hKδ⟩ := Metric.uniformEquicontinuous_iff.mp
    (CompactSpace.uniformEquicontinuous_of_equicontinuous
      hK.equicontinuous) η hη
  refine ⟨δ, hδ, fun P hP ↦ (measure_mono ?_).trans (hKS P hP)⟩
  rintro γ ⟨s, t, hst, hle⟩ hγK
  exact (hKδ s t hst ⟨γ, hγK⟩).not_ge hle

/-- **A tight set of laws of curves in a normed group is bounded and has a uniform modulus of
continuity, in probability.** If `S` is a tight set of measures on `C(α, E)`, then for all
`η, ε > 0` there are `R` and `δ > 0` such that, for every `P ∈ S`, the curves which have norm larger
than `R`, or two times closer than `δ` at which their values are at least `η` apart, have
`P`-measure at most `ε`. -/
theorem MeasureTheory.IsTightMeasureSet.exists_measure_lt_norm_or_continuity_modulus_le
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace C(α, E)] [CompactSpace α]
    {S : Set (Measure C(α, E))} (hS : IsTightMeasureSet S) {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ R : ℝ, ∃ δ > 0, ∀ P ∈ S,
      P {γ | R < ‖γ‖ ∨ ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ≤ ε := by
  obtain ⟨K, hK, hKS⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS _
    (ENNReal.half_pos hε.ne')
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hδS⟩ := hS.exists_measure_continuity_modulus_le η hη _ (ENNReal.half_pos hε.ne')
  refine ⟨R, δ, hδ, fun P hP ↦ ?_⟩
  rw [ofPred_or]
  refine (measure_union_le _ _).trans ((add_le_add ?_ (hδS P hP)).trans_eq (ENNReal.add_halves ε))
  exact (measure_mono fun γ hγ ↦ mt (hR γ) (not_le.2 hγ)).trans (hKS P hP)

/-- **Convergence in probability from a bound and a modulus of continuity.** Let `Y i` be random
curves with tight laws in a normed group, and let `D i` be random variables on the same spaces.
Suppose that for every `ε > 0` there is `η > 0` such that, for all `R` and all `δ > 0`, eventually
almost surely `D i` is within less than `ε` of `c` whenever `Y i` has norm at most `R` and varies by
less than `η` over times shorter than `δ`. Then `D i` tends to `c` in probability. -/
theorem MeasureTheory.IsTightMeasureSet.tendstoInProbability_of_norm_le_of_dist_lt
    {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace C(α, E)] [CompactSpace α] [Dist F]
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    {l : Filter ι} {Y : ∀ i, Ω i → C(α, E)} {D : ∀ i, Ω i → F} {c : F}
    (hY : IsTightMeasureSet (range fun i ↦ (μ i).map (Y i)))
    (hYm : ∀ᶠ i in l, AEMeasurable (Y i) (μ i))
    (h : ∀ ε > 0, ∃ η > 0, ∀ R : ℝ, ∀ δ > 0, ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ‖Y i ω‖ ≤ R →
      (∀ s t, dist s t < δ → dist (Y i ω s) (Y i ω t) < η) → dist (D i ω) c < ε) :
    TauCeti.TendstoInProbability μ D l c := by
  refine TauCeti.tendstoInProbability_iff_dist.2 fun ε hε ↦
    ENNReal.tendsto_nhds_zero.2 fun p hp ↦ ?_
  obtain ⟨η, hη, h⟩ := h ε hε
  obtain ⟨R, δ, hδ, hR⟩ := hY.exists_measure_lt_norm_or_continuity_modulus_le hη hp
  filter_upwards [hYm, h R δ hδ] with i hYi hi
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply hYi _).trans (hR _ ⟨i, rfl⟩))
  filter_upwards [hi] with ω hω hdist
  contrapose! hdist with hmem
  simp only [mem_preimage, mem_ofPred_eq, not_or, not_lt, not_exists, not_and, not_le] at hmem
  exact hω hmem.1 hmem.2

/-- **Convergence in probability of the distance of two random paths, from their beginnings.** Let
`f i` and `g i` be random paths on `[0, 1]`, each family with tight laws. If for every `a < 1` the
uniform distance between the paths stopped at `a` tends to `0` in probability, the uniform distance
between the paths tends to `0` in probability. -/
theorem MeasureTheory.IsTightMeasureSet.tendstoInProbability_dist_of_forall_stopAt
    [MeasurableSpace C(I, X)] {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {l : Filter ι} {f g : ∀ i, Ω i → C(I, X)}
    (hf : IsTightMeasureSet (range fun i ↦ (μ i).map (f i)))
    (hg : IsTightMeasureSet (range fun i ↦ (μ i).map (g i)))
    (hfm : ∀ᶠ i in l, AEMeasurable (f i) (μ i)) (hgm : ∀ᶠ i in l, AEMeasurable (g i) (μ i))
    (h : ∀ a < 1, TauCeti.TendstoInProbability μ
      (fun i ω ↦ dist (TauCeti.stopAt a (f i ω)) (TauCeti.stopAt a (g i ω))) l 0) :
    TauCeti.TendstoInProbability μ (fun i ω ↦ dist (f i ω) (g i ω)) l 0 := by
  refine TauCeti.tendstoInProbability_iff_dist.2 fun ε hε ↦
    ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hε4 : 0 < ε / 4 := by positivity
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by simp)
  obtain ⟨δ₁, hδ₁, hf⟩ := hf.exists_measure_continuity_modulus_le _ hε4 _ hη3
  obtain ⟨δ₂, hδ₂, hg⟩ := hg.exists_measure_continuity_modulus_le _ hε4 _ hη3
  -- Stop at a time `a` after which both paths vary little.
  obtain ⟨a, ha1, har⟩ : ∃ a : I, a < 1 ∧ 1 - min δ₁ δ₂ < (a : ℝ) := by
    obtain ⟨r, hr, hr1⟩ := exists_between
      (max_lt zero_lt_one (sub_lt_self (1 : ℝ) (lt_min hδ₁ hδ₂)))
    exact ⟨⟨r, (le_max_left _ _).trans hr.le, hr1.le⟩, Subtype.coe_lt_coe.1 hr1,
      (le_max_right _ _).trans_lt hr⟩
  have ha (s : I) : dist s (min s a) < min δ₁ δ₂ := by
    rcases le_total s a with hsa | hsa
    · simpa [hsa] using ⟨hδ₁, hδ₂⟩
    · rw [min_eq_right hsa, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hsa))]
      linarith [s.property.2]
  filter_upwards [hfm, hgm, ENNReal.tendsto_nhds_zero.1
    (TauCeti.tendstoInProbability_iff_dist.1 (h a ha1) _ hε4) _ hη3]
    with i hfi hgi hi
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans <|
    (add_le_add ((measure_union_le _ _).trans (add_le_add
      ((Measure.le_map_apply hfi _).trans (hf _ ⟨i, rfl⟩))
      ((Measure.le_map_apply hgi _).trans (hg _ ⟨i, rfl⟩)))) hi).trans_eq (ENNReal.add_thirds η))
  by_contra hbad
  simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_exists, not_and, not_le,
    Real.dist_eq, sub_zero, abs_dist] at hbad hω
  obtain ⟨⟨hfω, hgω⟩, hs⟩ := hbad
  refine hω.not_gt (((ContinuousMap.dist_le (by positivity : 0 ≤ 3 * (ε / 4))).2
    fun s ↦ ?_).trans_lt (by linarith))
  have h1 := hfω s (min s a) ((ha s).trans_le (min_le_left _ _))
  have h2 := hgω s (min s a) ((ha s).trans_le (min_le_right _ _))
  have h3 := (ContinuousMap.dist_apply_le_dist s).trans_lt hs
  rw [TauCeti.stopAt_apply, TauCeti.stopAt_apply] at h3
  rw [dist_comm] at h2
  linarith [dist_triangle4 (f i ω s) (f i ω (min s a)) (g i ω (min s a)) (g i ω s)]

/-- **Random curves converging in law are asymptotically equicontinuous in probability.** If random
curves `f i` with values in `C(α, X)`, for a compact pseudometric space `α`, converge in
distribution, then for all `η, ε > 0` there is `δ > 0` such that, eventually along the index filter,
`f i` has two times closer than `δ` at which its values are at least `η` apart with probability at
most `ε`. The filter is arbitrary, and the law of the limit need not be tight. -/
theorem MeasureTheory.TendstoInDistribution.exists_eventually_measure_continuity_modulus_le
    [CompactSpace α] [OpensMeasurableSpace C(α, X)] {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {f : ∀ i, Ω i → C(α, X)} {Z : Ω' → C(α, X)} (h : TendstoInDistribution f l Z μ μ') :
    ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l,
      μ i {ω | ∃ s t, dist s t < δ ∧ η ≤ dist (f i ω s) (f i ω t)} ≤ ε := by
  intro η hη ε hε
  -- The curves oscillating by `η` at scale `1 / (n + 1)` form decreasing closed sets `F n`.
  let F (n : ℕ) : Set C(α, X) := {γ | ∃ s t, dist s t ≤ 1 / ((n : ℝ) + 1) ∧ η ≤ dist (γ s) (γ t)}
  have hF (n : ℕ) : IsClosed (F n) := isClosed_setOf_exists_dist_le_and_le_dist _ _
  have hanti : Antitone F := fun m n hmn γ ⟨s, t, hst, hγ⟩ ↦
    ⟨s, t, hst.trans (Nat.one_div_le_one_div hmn), hγ⟩
  -- A curve is uniformly continuous, so it does not lie in all of them.
  have hempty : ⋂ n, F n = ∅ := by
    refine eq_empty_of_forall_notMem fun γ hγ ↦ ?_
    obtain ⟨δ, hδ, hγδ⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous γ.continuous) η hη
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨s, t, hst, hle⟩ := mem_iInter.1 hγ n
    exact (hγδ (hst.trans_lt hn)).not_ge hle
  have hlim := tendsto_measure_iInter_atTop (μ := μ'.map Z)
    (fun n ↦ (hF n).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨n, hn⟩ :=
    ProbabilityMeasure.exists_eventually_measure_isClosed_le_of_tendsto h.tendsto hF hlim hε
  refine ⟨1 / (n + 1), Nat.one_div_pos_of_nat, hn.mono fun i hi ↦ ?_⟩
  calc μ i {ω | ∃ s t, dist s t < 1 / ((n : ℝ) + 1) ∧ η ≤ dist (f i ω s) (f i ω t)}
      ≤ μ i (f i ⁻¹' F n) := measure_mono fun ω ⟨s, t, hst, hle⟩ ↦ ⟨s, t, hst.le, hle⟩
    _ ≤ (μ i).map (f i) (F n) := Measure.le_map_apply (h.forall_aemeasurable i) _
    _ ≤ ε := hi

namespace TauCeti

variable [MeasurableSpace X] [BorelSpace X] [OpensMeasurableSpace C(α, X)] {D : Set α}

/-- **Tightness criterion for laws of curves.** Let `α` be a Lindelöf pseudometric space, `X` a
complete pseudometric space, and `D ⊆ α` dense. A set `S` of measures on `C(α, X)` is tight if its
time marginals at the times of `D` are tight and it satisfies a uniform modulus of continuity in
probability: for all `η, ε > 0` there is `δ > 0` such that, for every `P ∈ S`, the curves with two
times closer than `δ` at which their values are at least `η` apart have `P`-measure at most `ε`. -/
theorem isTightMeasureSet_of_map_eval_of_continuity_modulus [LindelofSpace α]
    [CompleteSpace X]
    (hD : Dense D)
    (h_eval : ∀ t ∈ D, IsTightMeasureSet ((fun P : Measure C(α, X) ↦ P.map fun γ ↦ γ t) '' S))
    (h_mod : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S,
      P {γ | ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ≤ ε) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨T, hTD, hTc, hT⟩ := hD.exists_countable_dense_subset
  have : Countable T := hTc.to_subtype
  -- Split the budget `ε` over the oscillation scales `1 / (k + 1)` and the times of `T`.
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' (ℕ ⊕ T)
  choose δ hδpos hδ using fun k : ℕ ↦
    h_mod (1 / (k + 1)) Nat.one_div_pos_of_nat (ε' (.inl k)) (by exact_mod_cast hε'pos _)
  choose Q hQ hQS using fun t : T ↦ isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (h_eval t (hTD t.property)) (ε' (.inr t)) (by exact_mod_cast hε'pos _)
  -- The bad events: oscillating at scale `1 / (k + 1)`, or leaving `Q t` at time `t`.
  set B : ℕ ⊕ T → Set C(α, X) := Sum.elim
    (fun k ↦ {γ | ∃ s t, dist s t < δ k ∧ 1 / (k + 1 : ℝ) ≤ dist (γ s) (γ t)})
    (fun t ↦ (fun γ : C(α, X) ↦ γ t) ⁻¹' (Q t)ᶜ) with hB
  refine ⟨closure (⋃ i, B i)ᶜ, ?_, fun P hP ↦ ?_⟩
  · refine ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded hT ?_ ?_
    · refine (Metric.uniformEquicontinuous_iff.mpr fun e he ↦ ?_).equicontinuous
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
      refine ⟨δ k, hδpos k, fun s t hst γ ↦ ?_⟩
      have hγ : γ.val ∉ B (.inl k) := fun h ↦ γ.property (mem_iUnion.mpr ⟨_, h⟩)
      simp only [hB, Sum.elim_inl, mem_ofPred_eq, not_exists, not_and, not_le] at hγ
      exact (hγ s t hst).trans hk
    · intro t ht
      refine (hQ ⟨t, ht⟩).totallyBounded.subset ?_
      rintro _ ⟨γ, hγ, rfl⟩
      by_contra h
      exact hγ (mem_iUnion.mpr ⟨.inr ⟨t, ht⟩, h⟩)
  · calc P (closure (⋃ i, B i)ᶜ)ᶜ ≤ P (⋃ i, B i) :=
          measure_mono (compl_subset_comm.mp subset_closure)
      _ ≤ ∑' i, P (B i) := measure_iUnion_le B
      _ ≤ ∑' i, (ε' i : ℝ≥0∞) := tsum_le_tsum fun i ↦ ?_
      _ ≤ ε := hε'sum.le
    rcases i with k | t
    · exact hδ k P hP
    · exact (Measure.le_map_apply (continuous_eval_const (t : α)).aemeasurable
        _).trans (hQS t _ ⟨P, hP, rfl⟩)

/-- **Characterization of tight laws of curves.** Let `X` be a complete metric space and `D ⊆ α`
dense. A set `S` of measures on `C(α, X)` is tight if and only if its time marginals at the times
of `D` are tight and it satisfies a uniform modulus of continuity in probability. -/
theorem isTightMeasureSet_iff_map_eval_and_continuity_modulus [CompactSpace α]
    [CompleteSpace X] [T2Space X]
    (hD : Dense D) :
    IsTightMeasureSet S ↔
      (∀ t ∈ D, IsTightMeasureSet ((fun P : Measure C(α, X) ↦ P.map fun γ ↦ γ t) '' S)) ∧
        ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S,
          P {γ | ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ≤ ε :=
  ⟨fun hS ↦ ⟨fun t _ ↦ hS.map (continuous_eval_const t),
      hS.exists_measure_continuity_modulus_le⟩,
    fun h ↦ isTightMeasureSet_of_map_eval_of_continuity_modulus hD h.1 h.2⟩

/-- **Tightness on two overlapping windows.** For `a ≥ 1/2`, a set of measures on the paths
`[0, 1] → E` in a Hausdorff space is tight if and only if the laws of the path stopped at `a`
and the laws of the reversed path stopped at `a` are both tight. -/
theorem isTightMeasureSet_iff_map_stopAt_and_map_stopAt_comp_symm {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasurableSpace C(I, E)] [BorelSpace C(I, E)] {S : Set (Measure C(I, E))}
    {a : I} (ha : (1 / 2 : ℝ) ≤ a) :
    IsTightMeasureSet S ↔ IsTightMeasureSet (Measure.map (stopAt a) '' S) ∧
      IsTightMeasureSet
        (Measure.map (fun f ↦ stopAt a (f.comp ⟨σ, unitInterval.continuous_symm⟩)) '' S) := by
  have hc₁ : Continuous (stopAt (α := E) a) := continuous_stopAt a
  have hc₂ : Continuous fun f : C(I, E) ↦ stopAt a (f.comp ⟨σ, unitInterval.continuous_symm⟩) :=
    (continuous_stopAt a).comp (ContinuousMap.continuous_precomp _)
  refine ⟨fun h ↦ ⟨h.map hc₁, h.map hc₂⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  refine (isClosedEmbedding_stopAt_prodMk_stopAt_comp_symm ha).isProperMap.isTightMeasureSet_of_map
    (fun _ _ ↦ (hc₁.measurable.prodMk hc₂.measurable).aemeasurable) (.prodMk ?_ ?_)
  · simpa only [image_image, Measure.fst_map_prodMk hc₁.measurable hc₂.measurable] using h₁
  · simpa only [image_image, Measure.snd_map_prodMk hc₁.measurable hc₂.measurable] using h₂

end TauCeti
