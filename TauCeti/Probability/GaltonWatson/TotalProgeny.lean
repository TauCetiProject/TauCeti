/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Nat
public import TauCeti.Probability.Distributions.Poisson.ConvolutionPower
public import TauCeti.Probability.GaltonWatson.Process
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.MonotoneConvergence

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

## Main definitions

* `TauCeti.Probability.totalProgeny x`: the total progeny `∑ₙ xₙ ∈ ℕ∞` of a sequence of
  generation sizes.

## Main results

* `MeasureTheory.Measure.natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq`: Dwass's formula
  `k P_j(T = k) = j ν^{*k}{k - j}` for the chain started from `j ≤ k` individuals.
* `MeasureTheory.Measure.markovChainLaw_gwKernel_totalProgeny_eq_tsum`: the first-step
  decomposition `P_j(T = k) = ∑ₘ ν^{*j}{m} P_m(T = k - j)` for `j ≤ k`.
* `MeasureTheory.Measure.IsGaltonWatson.natCast_mul_measure_totalProgeny_eq`: the law of the
  total progeny of a Galton–Watson process, `k P(T = k) = ν^{*k}{k - 1}` for `k ≥ 1`.
* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_poissonMeasure`: Borel's law
  for Poisson offspring.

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
  have hle (c : ℕ∞) : MeasurableSet {x : ℕ → ℕ | totalProgeny x ≤ c} := by
    simp_rw [totalProgeny_def, tsum_eq_iSup_sum, iSup_le_iff, Set.ofPred_forall]
    refine MeasurableSet.iInter fun s => ?_
    have hs : Measurable fun x : ℕ → ℕ => ∑ i ∈ s, x i :=
      Finset.measurable_sum s fun i _ => measurable_pi_apply i
    simpa [← Nat.cast_sum] using
      hs (MeasurableSet.of_discrete (s := {n : ℕ | (n : ℕ∞) ≤ c}))
  refine measurable_to_countable' fun c => ?_
  have hfib : totalProgeny ⁻¹' {c} =
      {x | totalProgeny x ≤ c} ∩ ⋂ d ∈ Set.Iio c, {x | totalProgeny x ≤ d}ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_Iio, Set.mem_compl_iff, not_le, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.le, fun d hd => h ▸ hd⟩,
      fun h => le_antisymm h.1 (not_lt.1 fun hlt => (h.2 _ hlt).false)⟩
  rw [hfib]
  exact (hle c).inter (.biInter (Set.to_countable _) fun d _ => (hle d).compl)

/-- The paths with a given total progeny form a measurable set. -/
theorem measurableSet_totalProgeny_eq (c : ℕ∞) : MeasurableSet {x : ℕ → ℕ | totalProgeny x = c} :=
  measurable_totalProgeny (measurableSet_singleton c)

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti.Probability

variable {ν : Measure ℕ}

/-! ### The total progeny of the chain started from `j` individuals -/

variable [IsProbabilityMeasure ν]

/-- Started from `j` individuals, the total progeny is at least `j`: it equals `k < j` with
probability `0`. -/
theorem markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt {j k : ℕ} (hkj : k < j) :
    markovChainLaw (dirac j) ν.gwKernel {x | totalProgeny x = k} = 0 := by
  refine measure_mono_null ?_ (ae_iff.1 (markovChainLaw_dirac_ae_apply_zero ν.gwKernel j))
  intro x hx hx0
  have h := apply_zero_le_totalProgeny x
  rw [hx0, show totalProgeny x = k from hx] at h
  exact absurd (Nat.cast_le.1 h) (not_le.2 hkj)

/-- **First-step decomposition of the total progeny.** For `j ≤ k`, the chain started from `j`
individuals has total progeny `k` exactly when the chain from the next generation has total
progeny `k - j`, so `P_j(T = k) = ∑ₘ ν^{*j}{m} P_m(T = k - j)`. -/
theorem markovChainLaw_gwKernel_totalProgeny_eq_tsum {j k : ℕ} (hjk : j ≤ k) :
    markovChainLaw (dirac j) ν.gwKernel {x | totalProgeny x = k} =
      ∑' m, ν.convolutionPower j {m} *
        markovChainLaw (dirac m) ν.gwKernel {x | totalProgeny x = (k - j : ℕ)} := by
  have hE := measurableSet_totalProgeny_eq ((k - j : ℕ) : ℕ∞)
  have hae : {x : ℕ → ℕ | totalProgeny x = k} =ᵐ[markovChainLaw (dirac j) ν.gwKernel]
      (shift ℕ)^[1] ⁻¹' {x | totalProgeny x = (k - j : ℕ)} := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero ν.gwKernel j] with x hx0
    simp only [Function.iterate_one, Set.preimage_ofPred_eq, Set.mem_ofPred_eq]
    rw [totalProgeny_eq_add_shift, hx0]
    induction totalProgeny (shift ℕ x) using ENat.recTopCoe with
    | top => exact iff_of_false (by simp) (ENat.top_ne_natCast _)
    | coe t =>
      rw [← Nat.cast_add, Nat.cast_inj, Nat.cast_inj]
      omega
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
    rw [markovChainLaw_dirac_of_apply_eq_dirac gwKernel_zero,
      dirac_apply' _ (measurableSet_totalProgeny_eq _)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Set.indicator_of_notMem
        (by simpa [totalProgeny_def] using (Nat.cast_ne_zero.2 hk.ne').symm)]
      simp
  rw [markovChainLaw_gwKernel_totalProgeny_eq_tsum hjk]
  rcases hjk.eq_or_lt with rfl | hlt
  · -- `k = j`: only the empty next generation contributes
    rw [Nat.sub_self, tsum_eq_single 0 fun m hm =>
      by rw [markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt (Nat.pos_of_ne_zero hm), mul_zero]]
    rw [markovChainLaw_dirac_of_apply_eq_dirac gwKernel_zero,
      dirac_apply' _ (measurableSet_totalProgeny_eq _),
      Set.indicator_of_mem (by simp [totalProgeny_def]), Pi.one_apply, mul_one, mul_comm]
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
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton, ← hr,
      mul_left_comm, ih r hrk hmr]
    ring
  have hkey := natCast_mul_withDensity_convolutionPower_conv_apply ν hlt.le r
  rw [← hsum] at hkey
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  refine (ENNReal.mul_right_inj hr0 (ENNReal.natCast_ne_top r)).1 ?_
  rw [mul_left_comm, hkey]
  ring

/-! ### Galton–Watson processes -/

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- **The law of the total progeny** (Dwass). For a Galton–Watson process with offspring law `ν`
and `k ≥ 1`, `k P(T = k) = ν^{*k}{k - 1}`: the probability that `k` independent offspring
numbers add up to `k - 1`. The hypothesis `k ≥ 1` is needed: at `k = 0` the left side is `0`
and the right side is `1`. -/
theorem IsGaltonWatson.natCast_mul_measure_totalProgeny_eq (h : IsGaltonWatson ν Z μ) {k : ℕ}
    (hk : 1 ≤ k) :
    (k : ℝ≥0∞) * μ {ω | totalProgeny (fun n => Z n ω) = k} = ν.convolutionPower k {k - 1} := by
  have hpre : μ {ω | totalProgeny (fun n => Z n ω) = k} =
      markovChainLaw (dirac 1) ν.gwKernel {x | totalProgeny x = k} := by
    rw [← (isGaltonWatson_iff.1 h).map_eq,
      map_apply_of_aemeasurable (isGaltonWatson_iff.1 h).aemeasurable
        (measurableSet_totalProgeny_eq _), Set.preimage_ofPred_eq]
  rw [hpre, natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq hk, Nat.cast_one, one_mul]

/-- **Borel's law.** For a Galton–Watson process with Poisson offspring of mean `c`, the total
progeny is `k ≥ 1` with probability `e^{-ck} (ck)^{k-1} / k!`. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_of_poissonMeasure {c : ℝ≥0}
    (h : IsGaltonWatson (poissonMeasure c) Z μ) {k : ℕ} (hk : 1 ≤ k) :
    μ {ω | totalProgeny (fun n => Z n ω) = k} =
      ENNReal.ofReal (Real.exp (-(k * c)) * (k * c) ^ (k - 1) / k.factorial) := by
  have hdwass := h.natCast_mul_measure_totalProgeny_eq hk
  rw [poissonMeasure_convolutionPower, poissonMeasure_singleton] at hdwass
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine (ENNReal.mul_right_inj hk0 (ENNReal.natCast_ne_top k)).1 ?_
  rw [hdwass, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
  congr 1
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  field_simp

end MeasureTheory.Measure
