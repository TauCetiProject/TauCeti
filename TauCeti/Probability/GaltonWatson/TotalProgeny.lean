/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Nat
public import TauCeti.Probability.Distributions.Poisson.ConvolutionPower
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Process
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.MarkovChain.Reachability

/-!
# The law of the total progeny of a Galton–Watson process

The total progeny of a sequence `x : ℕ → ℕ` of generation sizes is `∑ₙ xₙ`, taken in `ℕ∞`
(`TauCeti.Probability.totalProgeny`); it is `⊤` exactly when infinitely many generations are
nonempty (`TauCeti.Probability.totalProgeny_eq_top_iff`). This file proves Dwass's formula for
its law: for a Galton–Watson process with offspring law `ν` and every `k ≥ 1`,

  `k P(T = k) = ν^{*k}{k - 1}`,

the probability that `k` independent offspring numbers add up to `k - 1`. More generally, for the
chain started from `j ≤ k` individuals, `k P_j(T = k) = j ν^{*k}{k - j}`. For Poisson offspring
of mean `c` this is Borel's law `P(T = k) = e^{-ck} (ck)^{k-1} / k!`.

The remaining mass sits at `⊤`: since `0` is absorbing, almost surely the total progeny is
infinite exactly when the process survives, so `P(T = ⊤) = 1 - q` for the extinction probability
`q`, and every tail `P(T ≥ k)` is `1 - q` plus the probability that `k ≤ T < ⊤`.

## Main definitions

* `TauCeti.Probability.totalProgeny x`: the total progeny `∑ₙ xₙ ∈ ℕ∞` of a sequence of
  generation sizes.

## Main results

* `TauCeti.Probability.measure_le_totalProgeny_eq_add`: `P(T ≥ k) = P(T ≥ k + 1) + P(T = k)` under
  any law of the generation sizes.
* `MeasureTheory.Measure.natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq`: Dwass's formula
  `k P_j(T = k) = j ν^{*k}{k - j}` for the chain started from `j ≤ k` individuals.
* `MeasureTheory.Measure.markovChainLaw_gwKernel_totalProgeny_eq_tsum`: the first-step
  decomposition `P_j(T = k) = ∑ₘ ν^{*j}{m} P_m(T = k - j)` for `j ≤ k`.
* `MeasureTheory.Measure.IsGaltonWatson.natCast_mul_measure_totalProgeny_eq`: the law of the
  total progeny of a Galton–Watson process, `k P(T = k) = ν^{*k}{k - 1}` for `k ≥ 1`. Its form with
  the factor `k` cancelled is
  `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_convolutionPower_eq`.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_le_totalProgeny_eq_one_sub_sum`: the tail
  `P(T ≥ k) = 1 - ∑_{1 ≤ i < k} ν^{*i}{i - 1} / i`, with
  `MeasureTheory.Measure.measureReal_markovChainLaw_gwKernel_le_totalProgeny_eq_one_sub_sum` for the
  chain started from `j` individuals.
* `MeasureTheory.Measure.modEq_offspringSpan_of_markovChainLaw_gwKernel_totalProgeny_ne_zero`: from
  `j` individuals, a finite total progeny of positive probability is `j` modulo the span of the
  offspring law. For a Galton–Watson process, `j = 1`, this is
  `MeasureTheory.Measure.IsGaltonWatson.modEq_offspringSpan_of_measure_totalProgeny_ne_zero`.
* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_poissonMeasure`: Borel's law
  for Poisson offspring.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_totalProgeny_eq_top`: `P(T = ⊤) = 1 - q`.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_le_totalProgeny_eq_add`:
  `P(T ≥ k) = 1 - q + P(k ≤ T < ⊤)`.

## Implementation notes

The proof works at the level of generation sizes rather than through a random-walk coding of the
tree. Write `a_j(k) = P_j(T = k)`. The Markov property at time
`1` gives `a_j(k) = ∑ₘ ν^{*j}{m} a_m(k - j)` for `j ≤ k`, while `a_j(k) = 0` for `j > k` and the
chain started from `0` stays at `0`. The claim `k a_j(k) = j ν^{*k}{k - j}` then follows by strong
induction on `k`: the induction hypothesis turns `(k - j) a_j(k)` into the mass at `k - j` of the
convolution of the size-biased measure `m ν^{*j}{m}` with `ν^{*(k-j)}`, and the Leibniz rule for
size-biasing convolutions shows that `k` times this mass is `j (k - j) ν^{*k}{k - j}`; this is the
exchangeability identity `E[S_j 1{S_k = n}] = (j / k) n P(S_k = n)` for sums of independent
offspring numbers.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press
  (2017), Theorem 3.13.
* M. Dwass, *The total progeny in a branching process and a related random walk*, J. Appl. Probab.
  6 (1969), 682–686.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- The **total progeny** `∑ₙ xₙ` of a sequence `x` of generation sizes, in `ℕ∞`. It is `⊤` exactly
when infinitely many generations are nonempty. -/
def totalProgeny (x : ℕ → ℕ) : ℕ∞ :=
  ∑' n, (x n : ℕ∞)

theorem totalProgeny_def (x : ℕ → ℕ) : totalProgeny x = ∑' n, (x n : ℕ∞) := (rfl)

/-- The total progeny of the zero sequence is `0`. -/
@[simp]
theorem totalProgeny_zero : totalProgeny 0 = 0 := by
  simp [totalProgeny_def]

/-- The total progeny vanishes exactly on the zero sequence. -/
@[simp]
theorem totalProgeny_eq_zero_iff {x : ℕ → ℕ} : totalProgeny x = 0 ↔ x = 0 := by
  simp [totalProgeny_def, tsum_eq_zero_iff, funext_iff]

/-- The total progeny is at most `c` exactly when every partial sum of the generation sizes is. -/
theorem totalProgeny_le_iff {x : ℕ → ℕ} {c : ℕ∞} :
    totalProgeny x ≤ c ↔ ∀ N, ((∑ n ∈ Finset.range N, x n : ℕ) : ℕ∞) ≤ c := by
  simp_rw [totalProgeny_def, Nat.cast_sum]
  exact ⟨fun h N => (sum_le_tsum _).trans h,
    CompleteLattice.summable.tsum_le_of_sum_range_le⟩

/-- The total progeny is `⊤` exactly when infinitely many generations are nonempty. -/
theorem totalProgeny_eq_top_iff {x : ℕ → ℕ} :
    totalProgeny x = ⊤ ↔ (Function.support x).Infinite := by
  refine ⟨fun h hfin => ?_, fun h => ENat.eq_top_iff_forall_ge.2 fun m => ?_⟩
  · rw [totalProgeny_def, tsum_eq_sum (s := hfin.toFinset) fun n hn => by simpa using hn,
      ← Nat.cast_sum] at h
    exact ENat.natCast_ne_top _ h
  · obtain ⟨t, hts, rfl⟩ := h.exists_subset_card_eq m
    calc (t.card : ℕ∞) = ∑ _n ∈ t, (1 : ℕ∞) := by simp
      _ ≤ ∑ n ∈ t, (x n : ℕ∞) := Finset.sum_le_sum fun n hn => by
          simpa [Nat.one_le_iff_ne_zero] using hts hn
      _ ≤ totalProgeny x := by rw [totalProgeny_def]; exact sum_le_tsum t

/-- If all generations from `N` on are empty, the total progeny is the finite sum of the first
`N` generation sizes. -/
theorem totalProgeny_eq_sum_range {x : ℕ → ℕ} {N : ℕ} (h : ∀ n ≥ N, x n = 0) :
    totalProgeny x = (∑ n ∈ Finset.range N, x n : ℕ) := by
  rw [totalProgeny_def, Nat.cast_sum]
  exact tsum_eq_sum fun n hn => by simp [h n (by simpa using hn)]

/-- The total progeny is the initial generation plus the total progeny of the shifted sequence. -/
theorem totalProgeny_eq_add_shift (x : ℕ → ℕ) :
    totalProgeny x = x 0 + totalProgeny (shift ℕ x) := by
  simp only [totalProgeny_def]
  exact tsum_eq_zero_add' CompleteLattice.summable

/-- The initial generation is part of the total progeny. -/
theorem apply_zero_le_totalProgeny (x : ℕ → ℕ) : (x 0 : ℕ∞) ≤ totalProgeny x := by
  rw [totalProgeny_eq_add_shift]
  exact le_self_add

/-- The total progeny is a measurable function of the generation sizes. -/
@[fun_prop]
theorem measurable_totalProgeny : Measurable totalProgeny := by
  refine measurable_of_Iic fun c => ?_
  simp_rw [Set.preimage, Set.mem_Iic, totalProgeny_le_iff, Set.ofPred_forall]
  refine MeasurableSet.iInter fun N => ?_
  have hN : Measurable fun x : ℕ → ℕ => ∑ n ∈ Finset.range N, x n :=
    Finset.measurable_sum _ fun n _ => measurable_pi_apply n
  exact hN (MeasurableSet.of_discrete (s := {m : ℕ | (m : ℕ∞) ≤ c}))

/-- The paths with a given total progeny form a measurable set. -/
theorem measurableSet_totalProgeny_eq (c : ℕ∞) : MeasurableSet {x : ℕ → ℕ | totalProgeny x = c} :=
  measurable_totalProgeny (measurableSet_singleton c)

/-- Under any law of the generation sizes, `P(T ≥ k) = P(T ≥ k + 1) + P(T = k)` for the total
progeny `T`. -/
theorem measure_le_totalProgeny_eq_add (μ : Measure (ℕ → ℕ)) (k : ℕ) :
    μ {x | (k : ℕ∞) ≤ totalProgeny x} =
      μ {x | ((k + 1 : ℕ) : ℕ∞) ≤ totalProgeny x} + μ {x | totalProgeny x = k} := by
  have h := (μ.map totalProgeny).measure_Ici_eq_singleton_add_Ioi (k : ℕ∞)
  rw [Measure.map_apply measurable_totalProgeny measurableSet_Ici,
    Measure.map_apply measurable_totalProgeny (measurableSet_singleton _),
    Measure.map_apply measurable_totalProgeny measurableSet_Ioi, add_comm] at h
  simpa only [Set.preimage, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff, Nat.cast_succ,
    ENat.add_one_le_iff (ENat.natCast_ne_top k)] using h

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti.Probability

variable {ν : Measure ℕ}

/-! ### The total progeny of the chain started from `j` individuals -/

variable [IsProbabilityMeasure ν]

/-- The chain started from no individuals stays at `0`, so its total progeny is `0`. -/
theorem markovChainLaw_dirac_zero_gwKernel_totalProgeny_eq (c : ℕ∞) :
    markovChainLaw (dirac 0) ν.gwKernel {x | totalProgeny x = c} = if c = 0 then 1 else 0 := by
  rw [markovChainLaw_dirac_of_apply_eq_dirac gwKernel_zero,
    dirac_apply' _ (measurableSet_totalProgeny_eq c), Set.indicator_apply]
  simp [← Pi.zero_def, eq_comm]

/-- Started from `j` individuals, the total progeny is at least `j`: it equals `k < j` with
probability `0`. -/
theorem markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt {j k : ℕ} (hkj : k < j) :
    markovChainLaw (dirac j) ν.gwKernel {x | totalProgeny x = k} = 0 := by
  refine measure_mono_null ?_ (ae_iff.1 (markovChainLaw_dirac_ae_apply_zero ν.gwKernel j))
  intro x hx hx0
  have h := apply_zero_le_totalProgeny x
  rw [hx0, Set.mem_ofPred.1 hx] at h
  exact absurd (Nat.cast_le.1 h) (not_le.2 hkj)

/-- **Infinite total progeny is survival.** The total progeny of the chain started from `j`
individuals is infinite with probability `1 - q ^ j`, where `q` is the extinction probability. -/
theorem measureReal_markovChainLaw_dirac_gwKernel_totalProgeny_eq_top (j : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel).real {x | totalProgeny x = ⊤} =
      1 - ν.extinctionProb ^ j := by
  -- `0` is absorbing, so almost surely the total progeny is infinite unless some generation is
  -- empty.
  have hae : {x : ℕ → ℕ | totalProgeny x = ⊤} =ᵐ[markovChainLaw (dirac j) ν.gwKernel]
      {x | ∃ n, x n = 0}ᶜ := by
    filter_upwards [Kernel.ae_markovChainLaw_eq_of_le gwKernel_zero (dirac j)] with x hx
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, totalProgeny_eq_top_iff]
    refine ⟨fun hinf ⟨n, hn⟩ ↦ hinf ((Set.finite_lt_nat n).subset fun m hm ↦ ?_), fun h ↦ ?_⟩
    · exact lt_of_not_ge fun hnm ↦ hm (hx n m hnm hn)
    · have hsupp : Function.support x = Set.univ := Set.eq_univ_of_forall fun n hn ↦ h ⟨n, hn⟩
      exact hsupp ▸ Set.infinite_univ
  rw [measureReal_congr hae, probReal_compl_eq_one_sub (by measurability),
    measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero]

/-- **First-step decomposition of the total progeny.** For `j ≤ k`, the chain started from `j`
individuals has total progeny `k` exactly when the chain from the next generation has total
progeny `k - j`, so `P_j(T = k) = ∑ₘ ν^{*j}{m} P_m(T = k - j)`. -/
theorem markovChainLaw_gwKernel_totalProgeny_eq_tsum {j k : ℕ} (hjk : j ≤ k) :
    markovChainLaw (dirac j) ν.gwKernel {x | totalProgeny x = k} =
      ∑' m, ν.convolutionPower j {m} *
        markovChainLaw (dirac m) ν.gwKernel {x | totalProgeny x = (k - j : ℕ)} := by
  have hE := measurableSet_totalProgeny_eq ((k - j : ℕ) : ℕ∞)
  have hk : (k : ℕ∞) = j + (k - j : ℕ) := by rw [← Nat.cast_add, Nat.add_sub_of_le hjk]
  have hae : {x : ℕ → ℕ | totalProgeny x = k} =ᵐ[markovChainLaw (dirac j) ν.gwKernel]
      (shift ℕ)^[1] ⁻¹' {x | totalProgeny x = (k - j : ℕ)} := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero ν.gwKernel j] with x hx0
    simp only [Function.iterate_one, Set.preimage_ofPred_eq, Set.mem_ofPred_eq]
    rw [totalProgeny_eq_add_shift, hx0, hk]
    exact (ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top j)).eq_iff
  rw [measure_congr hae, markovChainLaw_dirac_preimage_shift_iterate _ 1 hE, pow_one,
    gwKernel_apply, lintegral_countable']
  exact tsum_congr fun m => mul_comm _ _

/-- **Dwass's formula from `j` individuals.** For the Galton–Watson chain started from `j ≤ k`
individuals, `k P_j(T = k) = j ν^{*k}{k - j}`: for `k ≥ 1`, up to the factor `j / k`, the total
progeny is `k` with the probability that `k` independent offspring numbers add up to `k - j`. -/
theorem natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq {j k : ℕ} (hjk : j ≤ k) :
    (k : ℝ≥0∞) * markovChainLaw (dirac j) ν.gwKernel {x | totalProgeny x = k} =
      j * ν.convolutionPower k {k - j} := by
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- the chain started from no individuals has total progeny `0`
    rw [markovChainLaw_dirac_zero_gwKernel_totalProgeny_eq]
    split_ifs with hk0
    · simp [Nat.cast_eq_zero.1 hk0]
    · simp
  rw [markovChainLaw_gwKernel_totalProgeny_eq_tsum hjk]
  rcases hjk.eq_or_lt with rfl | hlt
  · -- `k = j`: only the empty next generation contributes
    rw [Nat.sub_self, tsum_eq_single 0 fun m hm =>
      by rw [markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt (Nat.pos_of_ne_zero hm), mul_zero]]
    simp only [markovChainLaw_dirac_zero_gwKernel_totalProgeny_eq, Nat.cast_zero, ↓reduceIte,
      mul_one]
  -- `j < k`: write `r = k - j ≥ 1` and apply the induction hypothesis at `r`
  set r := k - j with hr
  have hrk : r < k := by omega
  have hsum : (r : ℝ≥0∞) * ∑' m, ν.convolutionPower j {m} *
        markovChainLaw (dirac m) ν.gwKernel {x | totalProgeny x = (r : ℕ)} =
      ((ν.convolutionPower j).withDensity (fun n => (n : ℝ≥0∞)) ∗
        ν.convolutionPower (k - j)) {r} := by
    rw [conv_apply_singleton_nat, ← ENNReal.tsum_mul_left,
      tsum_eq_sum (s := Finset.range (r + 1)) fun m hm => by
        rw [markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt (by simpa using hm), mul_zero,
          mul_zero]]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
    rw [withDensity_apply_singleton (measurable_of_countable _), ← hr, mul_left_comm,
      ih r hrk hmr]
    ring
  have hkey := natCast_mul_withDensity_convolutionPower_conv_apply ν hlt.le r
  rw [← hsum] at hkey
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  refine (ENNReal.mul_right_inj hr0 (ENNReal.natCast_ne_top r)).1 ?_
  rw [mul_left_comm, hkey]
  ring

/-- **Tails of the total progeny from Dwass's formula, from `j` individuals.** For the chain started
from `j ≥ 1` individuals, the total progeny is at least `k` with probability
`1 - ∑_{j ≤ i < k} (j / i) ν^{*i}{i - j}`. -/
theorem measureReal_markovChainLaw_gwKernel_le_totalProgeny_eq_one_sub_sum {j : ℕ} (hj : 0 < j)
    (k : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel).real {x | (k : ℕ∞) ≤ totalProgeny x} =
      1 - ∑ i ∈ Finset.Ico j k, (j / i : ℝ) * (ν.convolutionPower i).real {i - j} := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := congrArg ENNReal.toReal
      (measure_le_totalProgeny_eq_add (markovChainLaw (dirac j) ν.gwKernel) k)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
      ← measureReal_def, ← measureReal_def, ih] at hstep
    rw [← sub_eq_of_eq_add hstep]
    rcases lt_or_ge k j with hkj | hjk
    · rw [measureReal_def, markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt hkj,
        Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
      simp
    · have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hj.trans_le hjk).ne'
      have hmass := congrArg ENNReal.toReal
        (natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq (ν := ν) hjk)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ← measureReal_def, ← measureReal_def] at hmass
      rw [Finset.sum_Ico_succ_top hjk, ← sub_sub, div_mul_eq_mul_div, ← hmass,
        mul_div_cancel_left₀ _ hk]

/-- **The span condition for the total progeny from `j` individuals.** If the total progeny of the
Galton–Watson chain started from `j` individuals is the finite number `k` with positive
probability, then `k ≡ j` modulo the span of the offspring law. For span `0`, that is `ν = δ₀`,
this says `k = j`. -/
theorem modEq_offspringSpan_of_markovChainLaw_gwKernel_totalProgeny_ne_zero {j k : ℕ}
    (h : markovChainLaw (dirac j) ν.gwKernel {x | totalProgeny x = k} ≠ 0) :
    k ≡ j [MOD ν.offspringSpan] := by
  have hjk : j ≤ k := not_lt.1 (mt markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt h)
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Nat.le_zero.1 hjk]
  have hpow : ν.convolutionPower k {k - j} ≠ 0 := by
    refine right_ne_zero_of_mul (a := (j : ℝ≥0∞)) ?_
    rw [← natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq hjk]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hk) h
  exact ((Nat.modEq_iff_dvd' hjk).2 (offspringSpan_dvd_of_convolutionPower_ne_zero hpow)).symm

/-! ### Galton–Watson processes -/

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- **The law of the total progeny** (Dwass). For a Galton–Watson process with offspring law `ν`
and `k ≥ 1`, `k P(T = k) = ν^{*k}{k - 1}`: the probability that `k` independent offspring
numbers add up to `k - 1`. The hypothesis `k ≥ 1` is needed: at `k = 0` the left side is `0`
and the right side is `1`. -/
theorem IsGaltonWatson.natCast_mul_measure_totalProgeny_eq (h : IsGaltonWatson ν Z μ) {k : ℕ}
    (hk : 1 ≤ k) :
    (k : ℝ≥0∞) * μ {ω | totalProgeny (fun n => Z n ω) = k} = ν.convolutionPower k {k - 1} := by
  rw [(isGaltonWatson_iff.1 h).measure_eq (measurableSet_totalProgeny_eq _),
    natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq hk, Nat.cast_one, one_mul]

/-- **Tails of the total progeny from Dwass's formula.** For a Galton–Watson process with offspring
law `ν`, the total progeny is at least `k` with probability
`1 - ∑_{1 ≤ i < k} ν^{*i}{i - 1} / i`. -/
theorem IsGaltonWatson.measureReal_le_totalProgeny_eq_one_sub_sum (h : IsGaltonWatson ν Z μ)
    (k : ℕ) :
    μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n => Z n ω)} =
      1 - ∑ i ∈ Finset.Ico 1 k, (ν.convolutionPower i).real {i - 1} / i := by
  have hmeas : MeasurableSet {x : ℕ → ℕ | (k : ℕ∞) ≤ totalProgeny x} :=
    measurable_totalProgeny (t := Set.Ici _) .of_discrete
  rw [(isGaltonWatson_iff.1 h).measureReal_eq hmeas,
    measureReal_markovChainLaw_gwKernel_le_totalProgeny_eq_one_sub_sum one_pos]
  simp [div_eq_inv_mul]

/-- Dwass's formula with the factor `k` cancelled: if `ν^{*k}{k - 1} = k x` for some `k ≥ 1`, then
the total progeny is `k` with probability `x`. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_of_convolutionPower_eq (h : IsGaltonWatson ν Z μ)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ≥0∞} (hx : ν.convolutionPower k {k - 1} = k * x) :
    μ {ω | totalProgeny (fun n => Z n ω) = k} = x := by
  refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk))
    (ENNReal.natCast_ne_top k)).1 ?_
  rw [h.natCast_mul_measure_totalProgeny_eq hk, hx]

/-- **The span condition for the total progeny.** If the total progeny of a Galton–Watson process
is the finite number `k` with positive probability, then `k ≡ 1` modulo the span of the offspring
law. For span `0`, that is `ν = δ₀`, this says `k = 1`. -/
theorem IsGaltonWatson.modEq_offspringSpan_of_measure_totalProgeny_ne_zero
    (h : IsGaltonWatson ν Z μ) {k : ℕ} (hk : μ {ω | totalProgeny (fun n => Z n ω) = k} ≠ 0) :
    k ≡ 1 [MOD ν.offspringSpan] := by
  rw [(isGaltonWatson_iff.1 h).measure_eq (measurableSet_totalProgeny_eq _)] at hk
  exact modEq_offspringSpan_of_markovChainLaw_gwKernel_totalProgeny_ne_zero hk

/-- **Borel's law.** For a Galton–Watson process with Poisson offspring of mean `c`, the total
progeny is `k ≥ 1` with probability `e^{-ck} (ck)^{k-1} / k!`. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_of_poissonMeasure {c : ℝ≥0}
    (h : IsGaltonWatson (poissonMeasure c) Z μ) {k : ℕ} (hk : 1 ≤ k) :
    μ {ω | totalProgeny (fun n => Z n ω) = k} =
      ENNReal.ofReal (Real.exp (-(k * c)) * (k * c) ^ (k - 1) / k.factorial) := by
  refine h.measure_totalProgeny_eq_of_convolutionPower_eq hk ?_
  rw [poissonMeasure_convolutionPower, poissonMeasure_singleton, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg k), ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
  congr 1
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  field_simp

/-- **Infinite total progeny is survival.** The total progeny of a Galton–Watson process with
extinction probability `q` is infinite with probability `1 - q`. -/
theorem IsGaltonWatson.measureReal_totalProgeny_eq_top (h : IsGaltonWatson ν Z μ) :
    μ.real {ω | totalProgeny (fun n => Z n ω) = ⊤} = 1 - ν.extinctionProb := by
  rw [measureReal_def, (isGaltonWatson_iff.1 h).measure_eq (measurableSet_totalProgeny_eq _),
    ← measureReal_def, measureReal_markovChainLaw_dirac_gwKernel_totalProgeny_eq_top, pow_one]

/-- **Tails of the total progeny and survival.** The total progeny `T` of a Galton–Watson process
with extinction probability `q` satisfies `P(T ≥ k) = 1 - q + P(k ≤ T < ⊤)`. -/
theorem IsGaltonWatson.measureReal_le_totalProgeny_eq_add (h : IsGaltonWatson ν Z μ) (k : ℕ) :
    μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n => Z n ω)} =
      1 - ν.extinctionProb + μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n => Z n ω) ∧
        totalProgeny (fun n => Z n ω) ≠ ⊤} := by
  have := h.isProbabilityMeasure
  have hT : NullMeasurableSet {ω | totalProgeny (fun n => Z n ω) = ⊤} μ :=
    (isGaltonWatson_iff.1 h).aemeasurable.nullMeasurableSet_preimage
      (measurableSet_totalProgeny_eq ⊤)
  rw [← measureReal_inter_add_sdiff₀ (s := {ω | (k : ℕ∞) ≤ totalProgeny (fun n => Z n ω)}) hT,
    ← h.measureReal_totalProgeny_eq_top]
  congr 2
  ext ω
  simp +contextual

end MeasureTheory.Measure
