/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Invariant
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.RatioLimit
public import TauCeti.Topology.UnitInterval.Half
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.HittingProbability
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.ReturnMean
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.RatioLimit

/-!
# Examples: the hypotheses of the ratio limit theorem

The ratio limit theorem
`ProbabilityTheory.Kernel.Invariant.ae_tendsto_sum_div_sum` for the nearest-neighbor walks
`TauCeti.Probability.integerWalk p` on `ℤ`, for which counting measure is invariant. Write `N_n(y)`
for the number of visits to `y` before time `n`.

* The symmetric walk has no invariant probability, and `N_n(0) / n → 0`; still
  `N_n(0) / N_n(1) → 1`, the ratio of the counting masses of `0` and `1`.
* The hypothesis `∫ g ∂μ ≠ 0` is needed. For the symmetric walk, take for `f` the indicator of `0`
  and for `g` the indicator of `0` minus that of `1`. Then `∫ g ∂μ = 0`, so that
  `∫ f ∂μ / ∫ g ∂μ` is the junk value `0`, but almost surely the ratios
  `N_n(0) / (N_n(0) - N_n(1))` are unbounded and have no limit.
* Recurrence is needed. The walk with `p = 2/3` is irreducible, but transient. Started at `0`, with
  positive probability it runs through `0, 1, 2, 1, 2` and never returns below `2`; on that event
  `N_n(0) / N_n(1) = 1 / 2` for all `n ≥ 4`, while the counting masses of `0` and `1` have ratio
  `1`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.RatioLimit

/-! ### The symmetric walk -/

-- There is no invariant probability, and the walk spends a vanishing fraction of time at `0`, but
-- it visits `0` and `1` equally often in the limit.
example (ν : Measure ℤ) :
    (¬ ∃ π : Measure ℤ, IsProbabilityMeasure π ∧ (integerWalk unitInterval.half).Invariant π) ∧
    ∀ᵐ ω ∂markovChainLaw ν (integerWalk unitInterval.half),
      Tendsto (fun n : ℕ => (visitCount ω 0 n : ℝ) / n) atTop (𝓝 0) ∧
      Tendsto (fun n => (visitCount ω 0 n : ℝ) / visitCount ω 1 n) atTop (𝓝 1) := by
  refine ⟨fun ⟨π, _, hπ⟩ => integerWalk_not_invariant_of_isProbabilityMeasure _ π hπ, ?_⟩
  filter_upwards [integerWalk_ae_tendsto_visitCount_div unitInterval.half ν,
    integerWalk_ae_tendsto_visitCount_div_visitCount (p := unitInterval.half) (by simp) ν]
    with ω h h'
  exact ⟨h 0, h' 0 1⟩

/-! ### A denominator with integral zero -/

/-- For the symmetric walk, the ratios `N_n(0) / (N_n(0) - N_n(1))` are almost surely unbounded. -/
theorem ae_frequently_lt_abs_visitCount_div_sub (ν : Measure ℤ) :
    ∀ᵐ ω ∂markovChainLaw ν (integerWalk unitInterval.half), ∀ C : ℝ,
      ∃ᶠ n in atTop,
        C < |(visitCount ω 0 n : ℝ) / ((visitCount ω 0 n : ℝ) - visitCount ω 1 n)| := by
  have : Kernel.IsIrreducible Measure.count (integerWalk unitInterval.half) :=
    (integerWalk_isIrreducible_iff _).2 (by norm_num)
  have hint (y : ℤ) : Integrable (({y} : Set ℤ).indicator (1 : ℤ → ℝ)) Measure.count :=
    (integrable_indicator_iff (measurableSet_singleton y)).2 (integrableOn_const (by simp))
  have hval (y : ℤ) : ∫ u, ({y} : Set ℤ).indicator (1 : ℤ → ℝ) u ∂Measure.count = 1 := by
    rw [integral_indicator_one (measurableSet_singleton y)]
    simp
  have h := (integerWalk_invariant_count unitInterval.half).ae_frequently_lt_abs_sum_div_sum
    ((integerWalk_isRecurrent_iff _ 0).2 (by simp))
    (f := ({0} : Set ℤ).indicator 1) (g := ({0} : Set ℤ).indicator 1 - ({1} : Set ℤ).indicator 1)
    (by rw [hval]; exact one_ne_zero) ((hint 0).sub (hint 1))
    (by simp only [Pi.sub_apply]; rw [integral_sub (hint 0) (hint 1), hval, hval, sub_self])
    (fun h => by simpa using congrFun h 0) ν
  simpa only [Pi.sub_apply, Finset.sum_sub_distrib, ← cast_visitCount_eq_sum_indicator] using h

-- So they have no real limit, neither the junk value `∫ f / ∫ g = 0` nor any other.
example (ν : Measure ℤ) :
    ∀ᵐ ω ∂markovChainLaw ν (integerWalk unitInterval.half), ∀ c : ℝ,
      ¬ Tendsto (fun n => (visitCount ω 0 n : ℝ) / ((visitCount ω 0 n : ℝ) - visitCount ω 1 n))
        atTop (𝓝 c) := by
  filter_upwards [ae_frequently_lt_abs_visitCount_div_sub ν] with ω hω c hc
  obtain ⟨n, hn, hn'⟩ := ((hω (|c| + 1)).and_eventually
    (hc.abs.eventually_lt_const (lt_add_one |c|))).exists
  exact lt_asymm hn hn'

/-! ### A transient walk -/

/-- Along a path that runs through `0, 1, 2, 1, 2` and is above `1` from time `4` on, the ratio
of the numbers of visits to `0` and to `1` tends to `1 / 2`. -/
private theorem tendsto_visitCount_div_visitCount {ω : ℕ → ℤ}
    (h : (fun i : Fin 5 => ω i) = ![0, 1, 2, 1, 2]) (h4 : ∀ k, 1 < ω (4 + k)) :
    Tendsto (fun n => (visitCount ω 0 n : ℝ) / visitCount ω 1 n) atTop (𝓝 (1 / 2)) := by
  have h0 : ω 0 = 0 := congrFun h 0
  have h1 : ω 1 = 1 := congrFun h 1
  have h2 : ω 2 = 2 := congrFun h 2
  have h3 : ω 3 = 1 := congrFun h 3
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have htail (y : ℤ) (hy : y ≤ 1) : visitCount (fun i => ω (4 + i)) y m = 0 :=
    visitCount_eq_zero_of_forall_ne fun i _ => (hy.trans_lt (h4 i)).ne'
  have hc0 : visitCount ω 0 4 = 1 := by simp [h0, h1, h2, h3]
  have hc1 : visitCount ω 1 4 = 2 := by simp [h0, h1, h2, h3]
  rw [visitCount_add, visitCount_add, htail 0 zero_le_one, htail 1 le_rfl, hc0, hc1]
  norm_num

/-- For `1 / 2 < p < 1`, the walk started at `0` has `N_n(0) / N_n(1) → 1 / 2` with positive
probability. -/
theorem markovChainLaw_setOf_tendsto_visitCount_div_pos {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < markovChainLaw (Measure.dirac 0) (integerWalk p)
      {ω | Tendsto (fun n => (visitCount ω 0 n : ℝ) / visitCount ω 1 n) atTop (𝓝 (1 / 2))} := by
  set P := markovChainLaw (Measure.dirac 0) (integerWalk p)
  set v : Fin (4 + 1) → ℤ := ![0, 1, 2, 1, 2]
  set B : Set (ℕ → ℤ) := {ω | ∃ k, ω k ≤ 1}ᶜ
  have hB : MeasurableSet B := by
    refine MeasurableSet.compl ?_
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurable_pi_apply k measurableSet_Iic
  have hp0 : 0 < (p : ℝ) := by linarith
  -- From `2` the walk stays above `1` with positive probability.
  have hstay : 0 < markovChainLaw (Measure.dirac 2) (integerWalk p) B := by
    have hlt : markovChainLaw (Measure.dirac 2) (integerWalk p) {ω | ∃ k, ω k ≤ 1} < 1 := by
      refine (integerWalk_markovChainLaw_dirac_setOf_exists_le_le hp0 1 1).trans_lt ?_
      rw [pow_one, ENNReal.ofReal_lt_one, div_lt_one hp0]
      linarith
    rw [prob_compl_eq_one_sub hB.of_compl]
    exact tsub_pos_of_lt hlt
  -- The walk runs through `0, 1, 2, 1, 2` with positive probability.
  have hprefix : 0 < P.map (fun ω (i : Fin (4 + 1)) => ω i.val) {v} := by
    have hup (x y : ℤ) (h : y = x + 1) : integerWalk p x {y} ≠ 0 := by
      rw [h, integerWalk_apply_add_one]
      exact (ENNReal.ofReal_pos.2 hp0).ne'
    have hdown (x y : ℤ) (h : y = x - 1) : integerWalk p x {y} ≠ 0 := by
      rw [h, integerWalk_apply_sub_one]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 hp1)).ne'
    rw [markovChainLaw_map_prefix_apply_singleton, pos_iff_ne_zero]
    refine mul_ne_zero (by simp [v]) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    fin_cases i
    exacts [hup _ _ rfl, hup _ _ rfl, hdown _ _ rfl, hup _ _ rfl]
  -- The two events are combined by the Markov property at time `4`.
  have hjoint : 0 < P.map (fun ω => ((fun i : Fin (4 + 1) => ω i.val), (shift ℤ)^[4] ω))
      ({v} ×ˢ B) := by
    rw [Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd,
      Measure.compProd_apply_prod (measurableSet_singleton v) hB, lintegral_singleton]
    refine ENNReal.mul_pos ?_ hprefix.ne'
    simpa [Kernel.comap_apply, v] using hstay.ne'
  rw [Measure.map_apply (.prodMk (by fun_prop) (measurable_shift_iterate 4))
    ((measurableSet_singleton v).prod hB)] at hjoint
  refine hjoint.trans_le (measure_mono fun ω hω => ?_)
  refine tendsto_visitCount_div_visitCount hω.1 fun k => not_le.1 fun hk => hω.2 ⟨k, ?_⟩
  simpa [shift_iterate_apply, add_comm] using hk

-- For `p = 2/3` the walk is irreducible and counting measure is invariant for it, with equal masses
-- at `0` and `1`; but it is transient, and it is not true that `N_n(0) / N_n(1) → 1` almost surely.
example {p : unitInterval} (hp : (p : ℝ) = 2 / 3) :
    Kernel.IsIrreducible Measure.count (integerWalk p) ∧
    (integerWalk p).Invariant Measure.count ∧ (integerWalk p).IsTransient 0 ∧
    ¬ ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p),
      Tendsto (fun n => (visitCount ω 0 n : ℝ) / visitCount ω 1 n) atTop (𝓝 1) := by
  refine ⟨(integerWalk_isIrreducible_iff p).2 (by rw [hp]; norm_num),
    integerWalk_invariant_count p, (integerWalk_isTransient_iff p 0).2 (by rw [hp]; norm_num),
    fun h => ?_⟩
  refine (markovChainLaw_setOf_tendsto_visitCount_div_pos (p := p) (by rw [hp]; norm_num)
    (by rw [hp]; norm_num)).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h] with ω hω h2
  exact absurd (tendsto_nhds_unique hω h2) (by norm_num)

end TauCeti.Examples.RatioLimit
