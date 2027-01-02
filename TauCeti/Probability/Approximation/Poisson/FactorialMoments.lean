/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Combinatorics.Enumerative.Bonferroni
import TauCeti.Data.Nat.Factorial.Asymptotics
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.Distributions.BetaNegativeBinomial.Moments
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.GeneratingFunction

/-!
# Discrete factorial-moment criterion for Poisson convergence

For measures on `ℕ`, convergence of all descending factorial moments to the powers of a
positive rate gives convergence of singleton masses and convergence in total variation.
At rate zero it suffices in addition that the first moment is eventually integrable.
The moment of order zero controls the total mass. For probability laws this gives weak
convergence, and for random variables it gives convergence in distribution.

The pointwise Bonferroni bounds in `TauCeti.Combinatorics.Enumerative.Bonferroni` lead
to an integral remainder estimate. For a positive rate, each limiting moment is nonzero,
so convergence implies eventual integrability at each fixed order. The exponential
series and the discrete Scheffé lemma then apply along any filter.

## Main results

* `TauCeti.Probability.abs_measureReal_singleton_sub_bonferroni_le` bounds the error
  by the next factorial moment divided by the corresponding factorials.
* `TauCeti.Probability.tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments_of_ge`
  only uses moments of order at least the specified point.
* `TauCeti.Probability.tendsto_tvDist_poissonMeasure_of_factorial_moments` uses Mathlib's
  full ℓ¹ distance, twice the half-ℓ¹ distance in the sequence criterion
  `TauCeti.Probability.poisson_totalVariation_limit_of_factorial_moments`.
* `TauCeti.Probability.poisson_pointMass_limit_of_factorial_moments` is the corresponding
  point-mass criterion for sequences of measures.

## References

* B. Bollobás, *Random Graphs*, 2nd ed., Cambridge Studies in Advanced Mathematics 73,
  Cambridge University Press (2001), Theorems 1.21–1.22, pp. 25–26.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Nat

namespace TauCeti.Probability

/-! ### Descending-factorial integrability and measure-level Bonferroni bounds -/

/-- Integrability of the truncated descending-factorial Bonferroni sum. -/
private theorem integrable_bonferroniSum {μ : Measure ℕ} [IsFiniteMeasure μ] {j m : ℕ}
    (hint : Integrable (fun x : ℕ => (x.descFactorial (j + m) : ℝ)) μ) :
    Integrable (fun x : ℕ => ∑ t ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)) μ :=
  integrable_finsetSum _ fun _ ht =>
    (integrable_descFactorial_of_le (Nat.add_le_add_left (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp ht)) j) hint).const_mul _

/-- Integrating the truncated descending-factorial Bonferroni sum term by term. -/
private theorem integral_bonferroniSum {μ : Measure ℕ} [IsFiniteMeasure μ] {j m : ℕ}
    (hint : Integrable (fun x : ℕ => (x.descFactorial (j + m) : ℝ)) μ) :
    ∫ x : ℕ,
        (∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)) ∂μ =
      ∑ t ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
          ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ := by
  rw [integral_finsetSum _ fun _ ht => (integrable_descFactorial_of_le
    (Nat.add_le_add_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) j) hint).const_mul _]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

/-- **Lower Bonferroni bound for a point mass via factorial moments.** For any finite measure `μ`
on `ℕ` whose `(j + 2L + 1)`-th descending factorial moment is finite, the odd-order truncation of
the alternating factorial-moment sum lower-bounds `μ.real {j}`. -/
theorem bonferroni_lower_measureReal_singleton {μ : Measure ℕ} [IsFiniteMeasure μ]
    (j L : ℕ) (hint : Integrable (fun x : ℕ => (x.descFactorial (j + 2 * L + 1) : ℝ)) μ) :
    ∑ t ∈ Finset.range (2 * L + 2),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
          ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ ≤
      μ.real {j} := by
  have hint' : Integrable (fun x : ℕ => (x.descFactorial (j + (2 * L + 1)) : ℝ)) μ := by
    simpa [Nat.add_assoc] using hint
  rw [← integral_bonferroniSum hint', ← integral_indicator_one (measurableSet_singleton j)]
  exact integral_mono (integrable_bonferroniSum hint')
    ((integrable_const _).indicator (measurableSet_singleton j))
    fun x => sum_neg_one_pow_descFactorial_div_le_indicator x j L

/-- **Upper Bonferroni bound for a point mass via factorial moments.** For any finite measure `μ`
on `ℕ` whose `(j + 2L)`-th descending factorial moment is finite, the even-order truncation of the
alternating factorial-moment sum upper-bounds `μ.real {j}`. -/
theorem bonferroni_upper_measureReal_singleton {μ : Measure ℕ} [IsFiniteMeasure μ]
    (j L : ℕ) (hint : Integrable (fun x : ℕ => (x.descFactorial (j + 2 * L) : ℝ)) μ) :
    μ.real {j} ≤
      ∑ t ∈ Finset.range (2 * L + 1),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
          ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ := by
  rw [← integral_bonferroniSum hint, ← integral_indicator_one (measurableSet_singleton j)]
  exact integral_mono ((integrable_const _).indicator (measurableSet_singleton j))
    (integrable_bonferroniSum hint)
    fun x => indicator_le_sum_neg_one_pow_descFactorial_div x j L

/-- **Quantitative Bonferroni remainder bound for a point mass.** For any finite measure `μ` on `ℕ`
with finite `(j + m + 1)`-th descending factorial moment, the truncation error at order `m` is at
most `(1 / (j! (m + 1)!)) * ∫ (x)_{j + m + 1} dμ`. -/
theorem abs_measureReal_singleton_sub_bonferroni_le {μ : Measure ℕ} [IsFiniteMeasure μ]
    (j m : ℕ) (hint : Integrable (fun x : ℕ => (x.descFactorial (j + m + 1) : ℝ)) μ) :
    |μ.real {j} -
        ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
            ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ| ≤
      (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) *
        ∫ x : ℕ, (x.descFactorial (j + m + 1) : ℝ) ∂μ := by
  have hint_m : Integrable (fun x : ℕ => (x.descFactorial (j + m) : ℝ)) μ :=
    integrable_descFactorial_of_le (Nat.le_succ _) hint
  have hind_int : Integrable (Set.indicator {j} (1 : ℕ → ℝ)) μ :=
    (integrable_const _).indicator (measurableSet_singleton j)
  rw [← integral_bonferroniSum hint_m, ← integral_indicator_one (measurableSet_singleton j),
    ← integral_sub hind_int (integrable_bonferroniSum hint_m), ← integral_const_mul]
  calc
    |∫ x : ℕ, (Set.indicator {j} (fun _ => (1 : ℝ)) x - ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)) ∂μ|
        ≤ ∫ x : ℕ, |Set.indicator {j} (fun _ => (1 : ℝ)) x - ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)| ∂μ := by
          simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs
    _ ≤ ∫ x : ℕ, (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (x.descFactorial (j + m + 1) : ℝ) ∂μ :=
        integral_mono (hind_int.sub (integrable_bonferroniSum hint_m)).abs (hint.const_mul _)
          fun x => abs_indicator_sub_sum_neg_one_pow_descFactorial_div_le x j m

/-! ### Factorial-moment criterion for Poisson convergence -/

/-- The alternating Bonferroni partial sums at the Poisson factorial moments `r ^ k` converge to
the Poisson point mass `(poissonMeasure r).real {j}` as the truncation order grows. -/
private theorem tendsto_bonferroni_poisson (r : ℝ≥0) (j : ℕ) :
    Tendsto
      (fun m => ∑ t ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (r : ℝ) ^ (j + t))
      atTop (𝓝 ((poissonMeasure r).real {j})) := by
  have hexp : HasSum (fun t : ℕ => (-(r : ℝ)) ^ t / (t ! : ℝ)) (Real.exp (-(r : ℝ))) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-(r : ℝ))
  have hlim := (hexp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
    ((r : ℝ) ^ j / (j ! : ℝ))
  refine hlim.congr' (Eventually.of_forall fun m => ?_) |>.trans ?_
  · rw [Function.comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_add, neg_eq_neg_one_mul, mul_pow]
    ring
  · rw [poissonMeasure_real_singleton, show (r : ℝ) ^ j / (j ! : ℝ) * Real.exp (-(r : ℝ)) =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (j ! : ℝ) by ring]

/-- The Poisson Bonferroni remainder `(r ^ (j + m + 1)) / (j! (m + 1)!)` vanishes as `m → ∞`. -/
private theorem tendsto_poisson_bonferroni_remainder (r : ℝ≥0) (j : ℕ) :
    Tendsto
      (fun m => (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (r : ℝ) ^ (j + m + 1))
      atTop (𝓝 0) := by
  have hterm := FloorSemiring.tendsto_pow_div_factorial_atTop (r : ℝ)
  have hshift := (hterm.comp (tendsto_add_atTop_nat 1)).const_mul ((r : ℝ) ^ j / (j ! : ℝ))
  rw [mul_zero] at hshift
  refine hshift.congr fun m => ?_
  rw [Function.comp_apply, show j + m + 1 = j + (m + 1) by omega, pow_add]
  ring

/-- Below `j` all descending factorials of order at least `j` vanish. -/
private theorem integral_descFactorial_restrict_Ici {μ : Measure ℕ} {j k : ℕ} (h : j ≤ k) :
    ∫ x : ℕ, (x.descFactorial k : ℝ) ∂μ.restrict (Set.Ici j) =
      ∫ x : ℕ, (x.descFactorial k : ℝ) ∂μ := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr ((lt_of_not_ge hx).trans_le h), Nat.cast_zero]

/-- Transfer the finite-measure remainder bound to an arbitrary measure by restricting to
the tail whose mass is controlled by the `j`th moment. -/
theorem abs_measureReal_singleton_sub_bonferroni_le_of_integrable {μ : Measure ℕ}
    (j m : ℕ) (hj : Integrable (fun x : ℕ ↦ (x.descFactorial j : ℝ)) μ)
    (hint : Integrable (fun x : ℕ ↦ (x.descFactorial (j + m + 1) : ℝ)) μ) :
    |μ.real {j} -
        ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) *
            ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂μ| ≤
      (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) *
        ∫ x : ℕ, (x.descFactorial (j + m + 1) : ℝ) ∂μ := by
  have : IsFiniteMeasure (μ.restrict (Set.Ici j)) := by
    refine isFiniteMeasure_restrict.mpr (lt_of_le_of_lt
      (hj.measure_le_integral (.of_forall fun _ ↦ Nat.cast_nonneg _) ?_) ENNReal.ofReal_lt_top).ne
    intro x hx
    exact_mod_cast Nat.descFactorial_pos.mpr (show j ≤ x from hx)
  have h := abs_measureReal_singleton_sub_bonferroni_le (μ := μ.restrict (Set.Ici j)) j m
    hint.restrict
  rw [measureReal_restrict_apply (measurableSet_singleton _),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (Set.self_mem_Ici)),
    integral_descFactorial_restrict_Ici (by omega : j ≤ j + m + 1)] at h
  simp_rw [integral_descFactorial_restrict_Ici (Nat.le_add_right j _)] at h
  exact h

/-- Convergence for a fixed singleton from the tail of the moment sequence. -/
private theorem tendsto_singleton_of_eventually_integrable {ι : Type*}
    {l : Filter ι} {ν : ι → Measure ℕ} (r : ℝ≥0) (j : ℕ)
    (hfinite : ∀ k, j ≤ k →
      ∀ᶠ i in l, Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν i))
    (hmom : ∀ k, j ≤ k →
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun i => (ν i).real {j}) l (𝓝 ((poissonMeasure r).real {j})) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hP := Metric.tendsto_nhds.mp (tendsto_bonferroni_poisson r j) (ε / 3) (by positivity)
  have hR := Metric.tendsto_nhds.mp (tendsto_poisson_bonferroni_remainder r j) (ε / 3)
    (by positivity)
  obtain ⟨m, hmP, hmR⟩ := (hP.and hR).exists
  let P : ℝ := ∑ t ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (r : ℝ) ^ (j + t)
  let S : ι → ℝ := fun i => ∑ t ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * ∫ x : ℕ, (x.descFactorial (j + t) : ℝ) ∂ν i
  have hS : Tendsto S l (𝓝 P) :=
    tendsto_finsetSum _ fun t _ => (hmom (j + t) (Nat.le_add_right j t)).const_mul _
  have hE : Tendsto (fun i => (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) *
      ∫ x : ℕ, (x.descFactorial (j + m + 1) : ℝ) ∂ν i) l
      (𝓝 ((1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (r : ℝ) ^ (j + m + 1))) :=
    (hmom (j + m + 1) (by omega)).const_mul _
  have hE_ev : ∀ᶠ i in l, (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) *
      ∫ x : ℕ, (x.descFactorial (j + m + 1) : ℝ) ∂ν i < ε / 3 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmR
    exact hE.eventually (gt_mem_nhds hmR)
  filter_upwards [hfinite j le_rfl, hfinite (j + m + 1) (by omega),
    Metric.tendsto_nhds.mp hS (ε / 3) (by positivity), hE_ev] with i hi hi_int hiS hiE
  have hbonf := abs_measureReal_singleton_sub_bonferroni_le_of_integrable j m hi hi_int
  rw [Real.dist_eq] at hmP hiS ⊢
  have htri1 := abs_sub_le ((ν i).real {j}) (S i) ((poissonMeasure r).real {j})
  have htri2 := abs_sub_le (S i) P ((poissonMeasure r).real {j})
  linarith

/-- If a factorial moment of order `k ≤ j` tends to zero, the mass at `j` vanishes. -/
private theorem tendsto_measureReal_singleton_zero_of_descFactorial {ι : Type*}
    {l : Filter ι} {ν : ι → Measure ℕ} {j k : ℕ} (hkj : k ≤ j)
    (hi : ∀ᶠ i in l, Integrable (fun x : ℕ ↦ (x.descFactorial k : ℝ)) (ν i))
    (h : Tendsto (fun i ↦ ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 0)) :
    Tendsto (fun i ↦ (ν i).real {j}) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hi] with i hi
  refine hi.measureReal_le_integral (.of_forall fun _ ↦ Nat.cast_nonneg _) ?_
  rintro x (rfl : x = j)
  exact_mod_cast Nat.descFactorial_pos.mpr hkj

/-- **Point-mass criterion using only orders at least `j`.** At rate zero only the moment
of order `max j 1` needs an eventual integrability hypothesis. -/
theorem tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments_of_ge {ι : Type*}
    {l : Filter ι} {ν : ι → Measure ℕ} (r : ℝ≥0) (j : ℕ)
    (hfinite : r = 0 → ∀ᶠ i in l,
      Integrable (fun x : ℕ ↦ (x.descFactorial (max j 1) : ℝ)) (ν i))
    (hmom : ∀ k, j ≤ k →
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun i => (ν i).real {j}) l (𝓝 ((poissonMeasure r).real {j})) := by
  by_cases hr : r = 0
  · subst r
    rcases eq_or_ne j 0 with rfl | hj
    · have h0 := hmom 0 le_rfl
      have h1 := hmom 1 (by omega)
      simp only [pow_zero] at h0
      simp only [NNReal.coe_zero, pow_one] at h1
      rw [poissonMeasure_zero, measureReal_def, Measure.dirac_apply_of_mem
        (Set.mem_singleton _), ENNReal.toReal_one]
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hd := tendsto_iff_norm_sub_tendsto_zero.mp h0
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        ?_ (show Tendsto _ l (𝓝 0) from by simpa only [zero_add] using h1.add hd)
      filter_upwards [hfinite rfl, h0.eventually_ne one_ne_zero] with i hi hi0
      have hfi : Integrable (fun x : ℕ ↦ (x.descFactorial 0 : ℝ)) (ν i) :=
        by_contra fun hn ↦ hi0 (integral_undef hn)
      have hb := abs_measureReal_singleton_sub_bonferroni_le_of_integrable 0 0 hfi hi
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, one_mul, div_one, Nat.zero_add] at hb
      simp only [Real.norm_eq_abs]
      exact (abs_sub_le _ _ _).trans (add_le_add_left hb _)
    · have hi := hfinite rfl
      rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr hj)] at hi
      have ht := hmom j le_rfl
      rw [NNReal.coe_zero, zero_pow hj] at ht
      simpa [poissonMeasure_zero, measureReal_def, hj] using
        tendsto_measureReal_singleton_zero_of_descFactorial (j := j) le_rfl hi ht
  refine tendsto_singleton_of_eventually_integrable r j ?_ hmom
  intro k hk
  filter_upwards [(hmom k hk).eventually_ne (pow_ne_zero _ (NNReal.coe_ne_zero.mpr hr))]
    with i hi
  exact by_contra fun h ↦ hi (integral_undef h)

/-- Point-mass convergence at every singleton. At rate zero, eventual integrability of
the first moment suffices for all singletons. -/
theorem tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments {ι : Type*}
    {l : Filter ι} {ν : ι → Measure ℕ} (r : ℝ≥0)
    (hfinite : r = 0 → ∀ᶠ i in l, Integrable (fun x : ℕ ↦ (x : ℝ)) (ν i))
    (hmom : ∀ k : ℕ,
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 ((r : ℝ) ^ k))) :
    ∀ j : ℕ, Tendsto (fun i ↦ (ν i).real {j}) l (𝓝 ((poissonMeasure r).real {j})) := by
  intro j
  by_cases hj : j = 0
  · subst j
    exact tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments_of_ge r 0
      (fun hr ↦ by simpa using hfinite hr) (fun k _ ↦ hmom k)
  by_cases hr : r = 0
  · subst r
    have h := hmom 1
    rw [NNReal.coe_zero, pow_one] at h
    have hi : ∀ᶠ i in l, Integrable (fun x : ℕ ↦ (x.descFactorial 1 : ℝ)) (ν i) := by
      simpa using hfinite rfl
    simpa [poissonMeasure_zero, measureReal_def, hj] using
      tendsto_measureReal_singleton_zero_of_descFactorial (Nat.one_le_iff_ne_zero.mpr hj) hi h
  exact tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments_of_ge r j
    (fun h ↦ (hr h).elim) (fun k _ ↦ hmom k)

/-- **Total-variation Poisson convergence from factorial moments.** At rate zero only the
first moment needs to be eventually integrable. Finiteness of the measures is not required
as a separate assumption since the moments of order zero converge to one. -/
theorem tendsto_tvDist_poissonMeasure_of_factorial_moments {ι : Type*} {l : Filter ι}
    {ν : ι → Measure ℕ} (r : ℝ≥0)
    (hfinite : r = 0 → ∀ᶠ i in l, Integrable (fun x : ℕ ↦ (x : ℝ)) (ν i))
    (hmom : ∀ k : ℕ,
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun i => tvDist (ν i) (poissonMeasure r)) l (𝓝 0) := by
  have huniv : Tendsto (fun i ↦ (ν i).real Set.univ) l
      (𝓝 ((poissonMeasure r).real Set.univ)) := by
    simpa [Nat.descFactorial_zero, integral_const, smul_eq_mul, mul_one, pow_zero, probReal_univ]
      using hmom 0
  exact tendsto_tvDist_of_tendsto_measureReal_singleton_of_tendsto_measureReal_univ
    (tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments r hfinite hmom) huniv

/-- **Weak convergence in `ProbabilityMeasure ℕ` from factorial moments.** -/
theorem tendsto_toProbabilityMeasure_poissonMeasure_of_factorial_moments {ι : Type*} {l : Filter ι}
    {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)] (r : ℝ≥0)
    (hfinite : r = 0 → ∀ᶠ i in l, Integrable (fun x : ℕ ↦ (x : ℝ)) (ν i))
    (hmom : ∀ k : ℕ,
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν i) l (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun i => (ν i).toProbabilityMeasure) l
      (𝓝 (poissonMeasure r).toProbabilityMeasure) :=
  ProbabilityMeasure.tendsto_of_tendsto_tvDist <|
    tendsto_tvDist_poissonMeasure_of_factorial_moments r hfinite hmom

/-- **Convergence in distribution to a Poisson random variable via factorial moments.** -/
theorem tendstoInDistribution_poisson_of_factorial_moments {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}
    {X : (i : ι) → Ω i → ℕ} {Z : Ω' → ℕ} (r : ℝ≥0)
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : HasLaw Z (poissonMeasure r) μ')
    (hfinite : r = 0 → ∀ᶠ i in l, Integrable (fun ω ↦ (X i ω : ℝ)) (μ i))
    (hmom : ∀ k : ℕ,
      Tendsto (fun i => ∫ ω, ((X i ω).descFactorial k : ℝ) ∂μ i) l (𝓝 ((r : ℝ) ^ k))) :
    TendstoInDistribution X l Z μ μ' := by
  have (i : ι) : IsProbabilityMeasure ((μ i).map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
  have hfin_map (hr : r = 0) :
      ∀ᶠ i in l, Integrable (fun x : ℕ ↦ (x : ℝ)) ((μ i).map (X i)) := by
    filter_upwards [hfinite hr] with i hi
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable (hX i)).mpr hi
  have hmom_map (k : ℕ) :
      Tendsto (fun i => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂((μ i).map (X i))) l
        (𝓝 ((r : ℝ) ^ k)) :=
    (hmom k).congr fun i => (integral_map (hX i)
      (f := fun x : ℕ => (x.descFactorial k : ℝ)) Measurable.of_discrete.aestronglyMeasurable).symm
  refine ⟨hX, hZ.aemeasurable, ?_⟩
  have hlim := tendsto_toProbabilityMeasure_poissonMeasure_of_factorial_moments
    (ν := fun i => (μ i).map (X i)) r hfin_map hmom_map
  have heq : (μ'.map Z).toProbabilityMeasure = (poissonMeasure r).toProbabilityMeasure :=
    Subtype.ext hZ.map_eq
  rwa [heq]

/-- **Factorial-moment Poisson criterion (point masses).** For measures on `ℕ` with finite
factorial moments converging to `r ^ k` for every `k`, every point mass converges to the
corresponding `Poisson(r)` mass, including `r = 0`. -/
theorem poisson_pointMass_limit_of_factorial_moments
    (ν : ℕ → Measure ℕ) (r : ℝ≥0)
    (hfinite : ∀ n k,
      Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν n))
    (hmom : ∀ k : ℕ,
      Tendsto (fun n => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν n)
        atTop (𝓝 ((r : ℝ) ^ k))) :
    ∀ j : ℕ, Tendsto (fun n => (ν n {j}).toReal) atTop
      (𝓝 ((ProbabilityTheory.poissonMeasure r {j}).toReal)) := by
  simpa only [measureReal_def] using
    tendsto_measureReal_singleton_poissonMeasure_of_factorial_moments (ν := ν) r
      (fun _ ↦ Eventually.of_forall fun n ↦ by simpa using hfinite n 1) hmom

/-- **Factorial-moment Poisson criterion (total variation).** For measures on `ℕ` whose
finite factorial moments converge to `r ^ k` for every `k`, the countable discrete total-variation
distance `(1 / 2) * ∑' j, |(ν n {j}).toReal - (poissonMeasure r {j}).toReal|` tends to `0`,
including `r = 0`. -/
theorem poisson_totalVariation_limit_of_factorial_moments
    (ν : ℕ → Measure ℕ) (r : ℝ≥0)
    (hfinite : ∀ n k,
      Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν n))
    (hmom : ∀ k : ℕ,
      Tendsto (fun n => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν n)
        atTop (𝓝 ((r : ℝ) ^ k))) :
    Tendsto (fun n => (1 / 2 : ℝ) * ∑' j : ℕ,
        |(ν n {j}).toReal - (ProbabilityTheory.poissonMeasure r {j}).toReal|)
      atTop (𝓝 0) := by
  have hfin (n : ℕ) : IsFiniteMeasure (ν n) := by
    simpa [integrable_const_iff] using hfinite n 0
  have htv := tendsto_tvDist_poissonMeasure_of_factorial_moments (ν := ν) r
    (fun _ ↦ Eventually.of_forall fun n ↦ by simpa using hfinite n 1) hmom
  simpa only [tvDist_eq_tsum_abs_singleton, measureReal_def, mul_zero] using
    htv.const_mul (1 / 2 : ℝ)

/-! ### Examples and sharpness checks -/

/-- **Worked example (Poisson limit of binomial laws).** Whenever `n * p n → r`, the binomial laws
`Bin(n, p n)` converge to `poissonMeasure r` in point masses and in total variation. -/
example (p : ℕ → unitInterval) (r : ℝ≥0)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 (r : ℝ))) :
    (∀ j : ℕ, Tendsto (fun n => (binomial n (p n) {j}).toReal) atTop
      (𝓝 ((poissonMeasure r {j}).toReal))) ∧
    Tendsto (fun n => (1 / 2 : ℝ) * ∑' j : ℕ,
        |(binomial n (p n) {j}).toReal - (poissonMeasure r {j}).toReal|)
      atTop (𝓝 0) := by
  have hfin : ∀ n k, Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (binomial n (p n)) :=
    fun n k => integrable_binomial _
  have hmom : ∀ k : ℕ,
      Tendsto (fun n => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂binomial n (p n))
        atTop (𝓝 ((r : ℝ) ^ k)) := by
    intro k
    simp_rw [integral_descFactorial_binomial]
    exact tendsto_id.natCast_descFactorial_mul_pow hp k
  exact ⟨poisson_pointMass_limit_of_factorial_moments (fun n => binomial n (p n)) r hfin hmom,
    poisson_totalVariation_limit_of_factorial_moments (fun n => binomial n (p n)) r hfin hmom⟩

/-- **Worked example (`r = 0` check via `Ber(1 / (n + 1))`).** At rate `0`, `poissonMeasure 0` is
`Measure.dirac 0`; the Bernoulli laws with success probability `1 / (n + 1)` satisfy all
factorial-moment hypotheses at `r = 0` and have half-ℓ¹ distance `1 / (n + 1)` from
`poissonMeasure 0`. -/
example :
    let p : ℕ → unitInterval := fun n =>
      ⟨1 / (n + 1 : ℝ), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    let ν : ℕ → Measure ℕ := fun n => bernoulliMeasure (1 : ℕ) 0 (p n)
    (∀ n, (1 / 2 : ℝ) * ∑' j : ℕ,
        |(ν n {j}).toReal - (poissonMeasure 0 {j}).toReal| = 1 / (n + 1 : ℝ)) ∧
    Tendsto (fun n => (1 / 2 : ℝ) * ∑' j : ℕ,
        |(ν n {j}).toReal - (poissonMeasure 0 {j}).toReal|) atTop (𝓝 0) := by
  intro p ν
  refine ⟨fun n => ?_, ?_⟩
  · rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have h0 : (ν n {0}).toReal = 1 - (p n : ℝ) := by simp [ν, unitInterval.coe_symm_eq]
      have h1 : (ν n {1}).toReal = (p n : ℝ) := by simp [ν]
      have hd0 : (Measure.dirac (0 : ℕ) {0}).toReal = 1 := by simp
      have hd1 : (Measure.dirac (0 : ℕ) {1}).toReal = 0 := by simp
      rw [h0, h1, poissonMeasure_zero, hd0, hd1, sub_zero, sub_right_comm, sub_self,
        zero_sub, abs_neg, abs_of_nonneg (unitInterval.nonneg _)]
      change 1 / 2 * (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) = _
      ring
    · intro j hj
      have hj0 : j ≠ 0 := fun h => hj (by simp [h])
      have hj1 : j ≠ 1 := fun h => hj (by simp [h])
      have hber : ν n {j} = 0 := bernoulliMeasure_apply_of_notMem_of_notMem (p n)
        (measurableSet_singleton j) (by simpa [eq_comm] using hj1) (by simpa [eq_comm] using hj0)
      simp [hber, poissonMeasure_zero, Measure.dirac_apply' _ (measurableSet_singleton _), hj0]
  · have hfin (n k : ℕ) : Integrable (fun x : ℕ => (x.descFactorial k : ℝ)) (ν n) := by
      simpa only [ν, ← binomial_one_eq_bernoulliMeasure] using integrable_binomial _
    have hmom (k : ℕ) :
        Tendsto (fun n => ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν n) atTop (𝓝 ((0 : ℝ) ^ k)) := by
      have hbin (n : ℕ) : ∫ x : ℕ, (x.descFactorial k : ℝ) ∂ν n =
          ((1 : ℕ).descFactorial k : ℝ) * (p n : ℝ) ^ k := by
        simpa only [ν, ← binomial_one_eq_bernoulliMeasure] using
          integral_descFactorial_binomial 1 k (p n)
      simp_rw [hbin]
      match k with
      | 0 => simp
      | 1 =>
        simpa [p] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      | k + 2 => simp
    exact poisson_totalVariation_limit_of_factorial_moments ν 0 hfin hmom

/-- **Sharpness check (matching the first two factorial moments does not suffice).**
The probability law
`(1/2) δ₀ + (1/2) δ₂` matches the `Poisson(1)` factorial moments of orders `k = 0, 1, 2` (all equal
to `1`), yet its point mass at `0` is `1 / 2 ≠ exp (-1) = (poissonMeasure 1).real {0}`. -/
example :
    let μ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    IsProbabilityMeasure μ ∧
    (∀ k ≤ 2, ∫ x : ℕ, (x.descFactorial k : ℝ) ∂μ = (1 : ℝ) ^ k) ∧
    (μ {0}).toReal ≠ (poissonMeasure 1 {0}).toReal := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hmom : ∀ k ≤ 2, ∫ x : ℕ, (x.descFactorial k : ℝ) ∂μ = (1 : ℝ) ^ k := by
    intro k hk
    have hint0 : Integrable (fun x : ℕ => (x.descFactorial k : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hint2 : Integrable (fun x : ℕ => (x.descFactorial k : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 from rfl,
      integral_add_measure hint0 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by simp,
      smul_eq_mul, smul_eq_mul]
    interval_cases k <;> norm_num [Nat.descFactorial]
  refine ⟨hprob, hmom, ?_⟩
  have hμ0 : (μ {0}).toReal = (1 / 2 : ℝ) := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hpo0 : (poissonMeasure 1 {0}).toReal = Real.exp (-1) := by
    simpa [measureReal_def] using poissonMeasure_real_singleton (1 : ℝ≥0) 0
  rw [hμ0, hpo0]
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  exact ne_of_gt <| by rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) hexp

/-- **The integrability hypothesis at rate zero cannot be dropped.** For the
beta-negative-binomial law with parameters `(1,1,1)`, every positive-order factorial
moment is nonintegrable. Its Bochner integral therefore defaults to zero, but the mass
at zero is only one half. -/
example :
    let μ := betaNegativeBinomialMeasure 1 1 1
    IsProbabilityMeasure μ ∧
      (∀ k : ℕ, ∫ x : ℕ, (x.descFactorial k : ℝ) ∂μ = (0 : ℝ) ^ k) ∧
      μ.real {0} = 1 / 2 ∧ μ.real {0} ≠ (poissonMeasure 0).real {0} := by
  intro μ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_betaNegativeBinomialMeasure zero_le_one zero_lt_one zero_lt_one
  have h0 : μ.real {0} = 1 / 2 := by
    rw [betaNegativeBinomialMeasure_real_singleton zero_le_one zero_lt_one zero_lt_one]
    norm_num [betaNegativeBinomialWeightReal_of_ne_zero one_ne_zero, Real.Gamma_one,
      beta_one_right (by norm_num : (0 : ℝ) ≤ 2), beta_one_right zero_le_one]
  refine ⟨hprob, fun k ↦ ?_, h0, ?_⟩
  · cases k with
    | zero => simp [Nat.descFactorial_zero, integral_const, probReal_univ]
    | succ k =>
      rw [zero_pow (Nat.succ_ne_zero k)]
      apply integral_undef
      rw [integrable_descFactorial_betaNegativeBinomialMeasure_iff zero_le_one
        zero_lt_one zero_lt_one]
      simp
  · rw [h0, poissonMeasure_zero]
    norm_num [measureReal_def]

end TauCeti.Probability
