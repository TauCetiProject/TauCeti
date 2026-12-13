/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Probability.LargeDeviations.Weak
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Probability.LargeDeviations.RateFunction

/-!
# Exponential tightness on Polish spaces

On a Polish space, a large deviation principle with a good rate function forces exponential
tightness. This is a partial converse to `TauCeti.Probability.HasWeakLDP.hasLDP`, which builds the
full principle from a weak one under exponential tightness.

The proof follows Kallenberg. Fix a level `L`, a complete metric, and a bound `B > 0` on the
inverse speed. For each `k`, the sublevel set `{I ≤ L + (k + 1) B + 1}` is compact, so finitely
many `1/(k+1)`-balls cover it, and the upper bound of the principle on the closed complement of
their union gives mass at most `exp (-(L + (k + 1) B) / ε i)` there, eventually along the filter.
The filter is assumed coarser than the cofinite filter, so only finitely many indices escape this
bound, and adding more balls handles each of them by continuity from above of its measure, which is
finite at all but finitely many indices. The intersection over `k` of these finite unions is totally
bounded, so its closure `K` is compact, and the mass of `Kᶜ` is at most
`∑ₖ exp (-(L + (k + 1) B) / ε i) ≤ exp (-L / ε i)`.

The hypothesis on the filter covers the sequences of the classical statement: `atTop` on `ℕ` is
the cofinite filter (`Nat.cofinite_eq_atTop`). An inverse speed tending to `0` is eventually
bounded (`Filter.Tendsto.isBoundedUnder_le`).

## Main results

* `TauCeti.Probability.HasLDP.isExponentiallyTight`: on a Polish space, along a filter coarser
  than the cofinite filter and at an eventually bounded inverse speed, a large deviation principle
  with a good rate function is exponentially tight.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021), Lemma 24.9(iii)
  and its proof, pp. 539–540.
* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Exercise 4.1.10.
-/

public section

open Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}
  {I : X → ℝ≥0∞}

/-- In a separable pseudometric space, let `S` be compact and `τ i` positive bounds such that every
open `U ⊇ S` has `μ i Uᶜ ≤ τ i` eventually along a filter coarser than the cofinite filter. Then for
every `r > 0` some finite union `V` of `r`-balls has `μ i Vᶜ ≤ τ i` for every index `i` at which
`μ i` is finite. -/
private lemma exists_finite_measure_compl_biUnion_ball_le_of_forall_isOpen [PseudoMetricSpace X]
    [SeparableSpace X] [OpensMeasurableSpace X] (hl : cofinite ≤ l) {S : Set X} (hS : IsCompact S)
    {r : ℝ} (hr : 0 < r) {τ : ι → ℝ≥0∞}
    (hτ : ∀ i, 0 < τ i) (hU : ∀ U, IsOpen U → S ⊆ U → ∀ᶠ i in l, μ i Uᶜ ≤ τ i) :
    ∃ t : Set X, t.Finite ∧ ∀ i, μ i Set.univ ≠ ∞ → μ i (⋃ x ∈ t, ball x r)ᶜ ≤ τ i := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, Set.finite_empty, fun i _ => by simp [Set.eq_empty_of_isEmpty]⟩
  -- The unions `V N` of the `r`-balls around the first `N` points of a dense sequence exhaust `X`.
  set x := denseSeq X
  set V : ℕ → Set X := fun N => ⋃ n ∈ Set.Iio N, ball (x n) r
  have hVo (N : ℕ) : IsOpen (V N) := isOpen_biUnion fun _ _ => isOpen_ball
  have hVm : Monotone V := fun _ _ h => Set.biUnion_subset_biUnion_left (Set.Iio_subset_Iio h)
  have hVU : ⋃ N, V N = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨n, hn⟩ := (denseRange_denseSeq X).exists_dist_lt y hr
    exact Set.mem_iUnion.2 ⟨n + 1, Set.mem_biUnion (Set.mem_Iio.2 n.lt_succ_self) hn⟩
  obtain ⟨N₀, hN₀⟩ := hS.elim_directed_cover V hVo (hVU ▸ Set.subset_univ S) hVm.directed_le
  -- Only finitely many indices violate the bound on `V N₀`, and each of them is handled by
  -- continuity from above of its finite measure.
  have hfin : {i | ¬μ i (V N₀)ᶜ ≤ τ i}.Finite := hl (hU _ (hVo N₀) hN₀)
  have hlim (i : ι) : ∀ᶠ N in atTop, μ i Set.univ ≠ ∞ → μ i (V N)ᶜ < τ i := by
    by_cases hi : μ i Set.univ = ∞
    · exact .of_forall fun _ h => absurd hi h
    have h := tendsto_measure_iInter_atTop (μ := μ i)
      (fun N => (hVo N).isClosed_compl.measurableSet.nullMeasurableSet)
      (fun _ _ h => Set.compl_subset_compl.2 (hVm h))
      ⟨0, ne_top_of_le_ne_top hi (measure_mono (Set.subset_univ _))⟩
    rw [← Set.compl_iUnion, hVU, Set.compl_univ, measure_empty] at h
    exact (h.eventually (gt_mem_nhds (hτ i))).mono fun _ hN _ => hN
  obtain ⟨N, hN, hNfin⟩ :=
    ((eventually_ge_atTop N₀).and ((eventually_all_finite hfin).2 fun i _ => hlim i)).exists
  refine ⟨x '' Set.Iio N, (Set.finite_Iio N).image x, fun i hi' => ?_⟩
  -- `Set.biUnion_image` leaves the unfolded body of `V N`; `change` folds it back.
  rw [Set.biUnion_image]
  change μ i (V N)ᶜ ≤ τ i
  by_cases hi : μ i (V N₀)ᶜ ≤ τ i
  · exact (measure_mono (Set.compl_subset_compl.2 (hVm hN))).trans hi
  · exact (hNfin i hi hi').le

/-- For a large deviation principle with a good rate function in a separable pseudometric space,
along a filter coarser than the cofinite filter, every real `c` and `r > 0` admit a finite union `V`
of `r`-balls with `μ i Vᶜ ≤ exp (-c / ε i)` at every index `i` at which `μ i` is finite. -/
private lemma HasLDP.exists_finite_measure_compl_biUnion_ball_le [PseudoMetricSpace X]
    [SeparableSpace X] [OpensMeasurableSpace X] (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I)
    (hl : cofinite ≤ l) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t : Set X, t.Finite ∧ ∀ i, μ i Set.univ ≠ ∞ →
      μ i (⋃ x ∈ t, ball x r)ᶜ ≤ ENNReal.ofReal (Real.exp (-c / ε i)) := by
  refine exists_finite_measure_compl_biUnion_ball_le_of_forall_isOpen hl
    (hI.isCompact_sublevel (ENNReal.ofReal (c + 1)) ENNReal.ofReal_ne_top) hr
    (fun i => ENNReal.ofReal_pos.2 (Real.exp_pos _))
    fun U hU hSU => h.eventually_measure_le_of_lt_biInf hU.isClosed_compl ?_
  -- Off `U ⊇ {I ≤ c + 1}` the rate exceeds `c + 1`.
  calc (c : EReal) < ((ENNReal.ofReal (c + 1) : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal]
        exact (EReal.coe_lt_coe_iff.2 (lt_add_one c)).trans_le
          (EReal.coe_le_coe_iff.2 (le_max_left _ _))
    _ ≤ ((⨅ x ∈ Uᶜ, I x : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 <|
          le_iInf₂ fun x hx => (not_le.1 fun hle => hx (hSU hle)).le

/-- Once `0 < e ≤ B`, the bounds `exp (-(L + (k + 1) * B) / e)` sum over `k` to at most
`exp (-L / e)`: each is at most `exp (-L / e) * 2⁻¹ ^ (k + 1)`, as `exp (-B / e) ≤ exp (-1) < 1/2`.
-/
private lemma tsum_ofReal_exp_neg_add_mul_div_le {e B : ℝ} (he : 0 < e) (heB : e ≤ B) (L : ℝ) :
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(L + (k + 1) * B) / e)) ≤
      ENNReal.ofReal (Real.exp (-L / e)) := by
  have hhalf : Real.exp (-B / e) ≤ 2⁻¹ := by
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_neg_one_lt_half.trans_eq (one_div 2)).le
    rw [div_le_iff₀ he]
    linarith
  have hk (k : ℕ) : ENNReal.ofReal (Real.exp (-(L + (k + 1) * B) / e)) ≤
      ENNReal.ofReal (Real.exp (-L / e)) * 2⁻¹ ^ (k + 1) := by
    have h : Real.exp (-(L + (k + 1) * B) / e) ≤ Real.exp (-L / e) * 2⁻¹ ^ (k + 1) :=
      calc Real.exp (-(L + (k + 1) * B) / e)
          = Real.exp (-L / e) * Real.exp (-B / e) ^ (k + 1) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            congr 1
            push_cast
            ring
        _ ≤ Real.exp (-L / e) * 2⁻¹ ^ (k + 1) := by gcongr
    simpa [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.inv_pow, Real.exp_nonneg] using
      ENNReal.ofReal_le_ofReal h
  calc ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(L + (k + 1) * B) / e))
      ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-L / e)) * 2⁻¹ ^ (k + 1) := tsum_le_tsum hk
    _ = ENNReal.ofReal (Real.exp (-L / e)) := by
      simp [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]

/-- **A large deviation principle on a Polish space is exponentially tight.** Let `X` be Polish
with measurable open sets, and `l` a filter coarser than the cofinite filter, for instance `atTop`
on `ℕ`. At an eventually bounded inverse speed, for instance one tending to `0`, a large deviation
principle with a good rate function is exponentially tight. -/
theorem HasLDP.isExponentiallyTight [TopologicalSpace X] [PolishSpace X] [OpensMeasurableSpace X]
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) (hl : cofinite ≤ l)
    (hε : IsBoundedUnder (· ≤ ·) l ε) : IsExponentiallyTight l ε μ := by
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨b, hb⟩ := hε
  set B : ℝ := b + 1
  refine isExponentiallyTight_iff.2 fun L => ?_
  -- For each `k`, a finite union of `1/(k+1)`-balls carries all but `exp (-(L + (k + 1) B) / ε i)`
  -- of the mass of every finite `μ i`.
  choose t ht htμ using fun k : ℕ => h.exists_finite_measure_compl_biUnion_ball_le hI hl
    (L + (k + 1) * B) (Nat.one_div_pos_of_nat (n := k))
  -- The intersection `W` of these unions is totally bounded, so its closure is compact.
  set W := ⋂ k : ℕ, ⋃ x ∈ t k, ball x (1 / (k + 1))
  have hW : TotallyBounded W := by
    refine Metric.totallyBounded_iff.2 fun δ hδ => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact ⟨t k, ht k, (Set.iInter_subset _ k).trans
      (Set.iUnion₂_mono fun x _ => ball_subset_ball hk.le)⟩
  -- The upper bound of the principle at `univ` makes the measures eventually finite.
  have hfinite : ∀ᶠ i in l, μ i Set.univ ≠ ∞ :=
    (h.eventually_measure_le_of_lt_biInf isClosed_univ (c := -1)
      ((EReal.coe_lt_coe_iff.2 neg_one_lt_zero).trans_le (EReal.coe_ennreal_nonneg _))).mono
      fun _ hi => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  refine ⟨closure W,
    isCompact_iff_totallyBounded_isComplete.2 ⟨hW.closure, isClosed_closure.isComplete⟩,
    limsup_le_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [h.eventually_pos, hb, hfinite] with i hi hib hfin
  have hbound : μ i (closure W)ᶜ ≤ ENNReal.ofReal (Real.exp (-L / ε i)) :=
    calc μ i (closure W)ᶜ ≤ μ i Wᶜ := measure_mono (Set.compl_subset_compl.2 subset_closure)
      _ ≤ ∑' k : ℕ, μ i (⋃ x ∈ t k, ball x (1 / (k + 1)))ᶜ := by
          rw [Set.compl_iInter]
          exact measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(L + (k + 1) * B) / ε i)) :=
          tsum_le_tsum fun k => htμ k i hfin
      _ ≤ ENNReal.ofReal (Real.exp (-L / ε i)) :=
          tsum_ofReal_exp_neg_add_mul_div_le (NNReal.coe_pos.2 hi)
            ((NNReal.coe_le_coe.2 hib).trans (lt_add_one _).le) L
  refine (TauCeti.ENNReal.coe_mul_log_monotone (ε i) hbound).trans_eq ?_
  simpa using TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul hi (-L) 1

end TauCeti.Probability
