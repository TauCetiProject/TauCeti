/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.GaltonWatson.FixedPoint
public import TauCeti.Probability.GaltonWatson.Process
import Mathlib.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.MarkovChain.Reachability

/-!
# The extinction probability of a Galton–Watson process

Let `ν` be an offspring law, a probability measure on `ℕ`, with generating function
`f = pgf id ν` and mean `m = ν.offspringMean` in `[0, ∞]`. The extinction probability
`ν.extinctionProb` is the probability that the Galton–Watson chain started from one individual
reaches `0`, computed under its path law on `ℕ → ℕ`.

Since `0` is absorbing, almost every path that has reached `0` stays there
(`ProbabilityTheory.Kernel.ae_markovChainLaw_eq_of_le` with
`MeasureTheory.Measure.gwKernel_zero`), so up to null sets the events `{Z n = 0}` of extinction by
generation `n` increase, and their union is the event of extinction. They have probability
`f^[n] 0`, so the extinction probability is the limit of the iterates `f^[n] 0`, and by the
fixed-point analysis of `f` it is the least fixed point of `f` in
`[0, 1]`; it is `1` exactly when `m ≤ 1` and `ν` is not the point mass at `1`. Started from `j`
individuals, the chain dies out with probability `q ^ j`, where `q` is the extinction probability.

## Main definitions

* `MeasureTheory.Measure.extinctionProb ν`: the extinction probability of the Galton–Watson
  process with offspring law `ν`.

## Main results

* `MeasureTheory.Measure.measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero`: the chain
  started from `j` individuals dies out with probability `q ^ j`.
* `MeasureTheory.Measure.extinctionProb_eq_iSup`: `q` is the supremum of the iterates `f^[n] 0`.
* `MeasureTheory.Measure.isLeast_extinctionProb`: `q` is the least fixed point of `f` in
  `[0, 1]`; in particular `0 ≤ q ≤ 1` and `f q = q` (`extinctionProb_nonneg`,
  `extinctionProb_le_one`, `pgf_extinctionProb`).
* `MeasureTheory.Measure.extinctionProb_eq_zero_iff`: `q = 0` if and only if `ν {0} = 0`.
* `MeasureTheory.Measure.extinctionProb_le_of_pgf_le`: if `f s ≤ s` for some `s ≥ 0`, then `q ≤ s`.
* `MeasureTheory.Measure.eq_extinctionProb_of_pgf_eq_self`: unless `ν {1} = 1`, any fixed point
  of `f` in `[0, 1)` equals `q`; in particular there is none when `q = 1`.
* `MeasureTheory.Measure.eq_extinctionProb_or_eq_one_of_le_pgf`: unless `ν {1} = 1`, the only
  points `s` of `[q, 1]` with `s ≤ f s` are `q` and `1`.
* `MeasureTheory.Measure.deriv_pgf_extinctionProb_lt_one`: unless `ν {1} = 1`, if `q < 1` then
  `f' q < 1`.
* `MeasureTheory.Measure.extinctionProb_eq_one_iff`,
  `MeasureTheory.Measure.extinctionProb_lt_one_iff`: `q = 1` if and only if `m ≤ 1` and
  `ν {1} ≠ 1`, and `q < 1` if and only if `m > 1` or `ν {1} = 1`.
* `MeasureTheory.Measure.mem_Ioc_and_pgf_one_sub_eq_iff`: unless `ν {1} = 1`, a real `ζ ∈ (0, 1]`
  solves `f (1 - ζ) = 1 - ζ` if and only if `m > 1` and `ζ = 1 - q`.
* `MeasureTheory.Measure.extinctionProb_bernoulliMeasure_two_zero`: for binary splitting
  `(1 - a) δ₀ + a δ₂`, `q = (1 - a) / max a (1 - a)`, which is `(1 - a) / a` for `a ≥ 1 / 2`
  (`extinctionProb_bernoulliMeasure_two_zero_of_half_le`).
* `MeasureTheory.Measure.apply_singleton_zero_ne_zero_of_offspringMean_le_one`: if `m ≤ 1`
  and `ν` is not the point mass at `1`, then `ν` charges `0`.
* `TauCeti.Probability.tendsto_iterate_pgf_zero_nhdsLT_one`: if `0 < m ≤ 1` and `ν` is not the
  point mass at `1`, the iterates `f^[n] 0` tend to `1` from below.
* `TauCeti.Probability.tendsto_one_sub_iterate_pgf_zero_nhdsGT_zero`: if `0 < m ≤ 1` and `ν` is
  not the point mass at `1`, the survival probabilities `1 - f^[j] 0` tend to `0` from above.
* `TauCeti.Probability.one_sub_iterate_pgf_zero_succ_lt`: if `m ≠ 0` and `ν {0} ≠ 0`, the
  survival probabilities `1 - f^[j] 0` strictly decrease.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_eq_zero`,
  `MeasureTheory.Measure.IsGaltonWatson.measure_pos`,
  `MeasureTheory.Measure.IsGaltonWatson.measureReal_pos`: for a Galton–Watson process `Z`,
  `P(Z n = 0) = f^[n] 0` and `P(Z n > 0) = 1 - f^[n] 0`;
  `MeasureTheory.Measure.IsGaltonWatson.ofReal_measureReal_pos` is the survival probability
  `1 - f^[n] 0` read in `𝕜 = ℝ` or `ℂ`.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_pos_pos`: if `m ≠ 0`, then
  `P(Z n > 0) > 0` for every `n`; `MeasureTheory.Measure.IsGaltonWatson.measure_pos_eq_zero_iff`:
  `P(Z n > 0) = 0` if and only if `n ≠ 0` and `m = 0`;
  `MeasureTheory.Measure.IsGaltonWatson.isProbabilityMeasure_cond_pos`: if `m ≠ 0`, the law
  conditioned on survival to generation `n` is a probability measure.
* `MeasureTheory.Measure.IsGaltonWatson.integral_pow_cond_pos`: on the closed unit disc of `ℝ` or
  `ℂ`, the generating function of `Z n` given `Z n > 0` is
  `(f^[n] w - f^[n] 0) / (1 - f^[n] 0)`; `MeasureTheory.Measure.IsGaltonWatson.setIntegral_pow_pos`
  is the unnormalised form.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_exists_eq_zero`: `P(∃ n, Z n = 0) = q`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Section 5.1, Corollary 5.3 and Proposition 5.4.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press
  (2019), Section 4.3.4, Theorems 4.3.10 to 4.3.12 and Exercise 4.3.12.
-/

public section

noncomputable section

open Filter Set ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- After `n` generations, the descendants of `j` individuals have died out with probability
`(f^[n] 0) ^ j`, where `f` is the offspring generating function. -/
theorem gwKernel_pow_apply_real_singleton_zero (n j : ℕ) :
    ((ν.gwKernel ^ n) j).real {0} = (pgf id ν)^[n] 0 ^ j := by
  rw [← pgf_zero, pgf_gwKernel_pow_apply n j (by simp)]

/-- For a Galton–Watson chain with an arbitrary initial measure, the measures of the events of
extinction by generation `n` converge to the measure of the event of extinction. -/
theorem tendsto_markovChainLaw_gwKernel_setOf_eq_zero (ρ : Measure ℕ) :
    Tendsto (fun n => markovChainLaw ρ ν.gwKernel {x | x n = 0}) atTop
      (𝓝 (markovChainLaw ρ ν.gwKernel {x | ∃ n, x n = 0})) :=
  Kernel.tendsto_markovChainLaw_setOf_eq_of_absorbing gwKernel_zero ρ

/-- The **extinction probability** of the Galton–Watson process with offspring law `ν`: the
probability that the chain with kernel `ν.gwKernel` started from one individual reaches `0`. -/
def extinctionProb (ν : Measure ℕ) [IsProbabilityMeasure ν] : ℝ :=
  (markovChainLaw (dirac 1) ν.gwKernel).real {x | ∃ n, x n = 0}

/-- The extinction probability is the probability that the chain started at `1` reaches `0`. -/
theorem extinctionProb_def :
    ν.extinctionProb = (markovChainLaw (dirac 1) ν.gwKernel).real {x | ∃ n, x n = 0} :=
  (rfl)

/-- The probability that the chain started from `j` individuals has died out by generation `n` is
`(f^[n] 0) ^ j`. -/
theorem measureReal_markovChainLaw_dirac_gwKernel_eq_zero (n j : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel).real {x | x n = 0} = (pgf id ν)^[n] 0 ^ j := by
  rw [measureReal_def, markovChainLaw_setOf_apply_eq_comp, dirac_bind (Kernel.measurable _),
    ← measureReal_def, gwKernel_pow_apply_real_singleton_zero]

/-- The chain started from `j` individuals dies out with probability `(⨆ n, f^[n] 0) ^ j`. -/
private theorem measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero_eq_iSup (j : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel).real {x | ∃ n, x n = 0} =
      (⨆ n, (pgf id ν)^[n] 0) ^ j := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_markovChainLaw_gwKernel_setOf_eq_zero (ν := ν) (dirac j))
  refine tendsto_nhds_unique h ?_
  simp only [Function.comp_def, ← measureReal_def,
    measureReal_markovChainLaw_dirac_gwKernel_eq_zero]
  exact (tendsto_iterate_pgf_zero ν).pow j

/-- The extinction probability `q` is the supremum of the probabilities `f^[n] 0` of extinction by
generation `n`. -/
theorem extinctionProb_eq_iSup : ν.extinctionProb = ⨆ n, (pgf id ν)^[n] 0 := by
  rw [extinctionProb_def, measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero_eq_iSup,
    pow_one]

/-- The chain started from `j` individuals dies out with probability `q ^ j`, where `q` is the
extinction probability. -/
theorem measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero (j : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel).real {x | ∃ n, x n = 0} = ν.extinctionProb ^ j := by
  rw [measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero_eq_iSup, extinctionProb_eq_iSup]

/-- The extinction probability is the least fixed point of the offspring generating function in
`[0, 1]`. -/
theorem isLeast_extinctionProb :
    IsLeast {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ pgf id ν s = s} ν.extinctionProb := by
  rw [extinctionProb_eq_iSup]
  exact isLeast_iSup_iterate_pgf_zero ν

/-- The extinction probability is nonnegative. -/
theorem extinctionProb_nonneg : 0 ≤ ν.extinctionProb :=
  isLeast_extinctionProb.1.1

/-- The extinction probability is at most `1`. -/
theorem extinctionProb_le_one : ν.extinctionProb ≤ 1 :=
  isLeast_extinctionProb.1.2.1

/-- The extinction probability is a fixed point of the offspring generating function. -/
@[simp]
theorem pgf_extinctionProb : pgf id ν ν.extinctionProb = ν.extinctionProb :=
  isLeast_extinctionProb.1.2.2

/-- The extinction probability is zero if and only if almost surely every individual has a child. -/
@[simp]
theorem extinctionProb_eq_zero_iff : ν.extinctionProb = 0 ↔ ν {0} = 0 := by
  rw [← measureReal_eq_zero_iff, ← pgf_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [h] using pgf_extinctionProb (ν := ν)
  · exact le_antisymm (isLeast_extinctionProb.2 ⟨le_rfl, zero_le_one, h⟩) extinctionProb_nonneg

/-- If the offspring generating function `f` satisfies `f s ≤ s` at some `s ≥ 0`, then the
extinction probability is at most `s`. -/
theorem extinctionProb_le_of_pgf_le {s : ℝ} (hs : 0 ≤ s) (hfs : pgf id ν s ≤ s) :
    ν.extinctionProb ≤ s := by
  rw [extinctionProb_eq_iSup]
  exact ciSup_le (iterate_pgf_zero_le ν hs hfs)

/-- Unless `ν` is the point mass at `1`, any fixed point of the offspring generating function in
`[0, 1)` equals the extinction probability; in particular there is none when the extinction
probability is `1`. -/
theorem eq_extinctionProb_of_pgf_eq_self (h1 : ν {1} ≠ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hfs : pgf id ν s = s) : s = ν.extinctionProb := by
  have hmem : s ∈ {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ pgf id ν s = s} := ⟨hs0, hs1.le, hfs⟩
  rw [setOf_pgf_eq_self_eq_pair ν h1 isLeast_extinctionProb] at hmem
  exact hmem.resolve_right hs1.ne

/-- Unless `ν` is the point mass at `1`, the only points `s` of `[q, 1]` with `s ≤ f s`, where `q`
is the extinction probability and `f` the offspring generating function, are `q` and `1`. -/
theorem eq_extinctionProb_or_eq_one_of_le_pgf (h1 : ν {1} ≠ 1) {s : ℝ}
    (hqs : ν.extinctionProb ≤ s) (hs1 : s ≤ 1) (hfs : s ≤ pgf id ν s) :
    s = ν.extinctionProb ∨ s = 1 := by
  rcases (ν.measure_singleton_add_measure_singleton_le zero_ne_one).lt_or_eq with h | h
  · -- strictly between the fixed points `q` and `1`, the graph of `f` lies below the diagonal
    by_contra! hs
    exact (pgf_lt_self_of_add_lt_one ν h extinctionProb_nonneg le_rfl pgf_extinctionProb
      (by simp) (hqs.lt_of_ne' hs.1) (hs1.lt_of_ne hs.2)).not_ge hfs
  · -- here `q = 1`
    have hq := eq_one_of_pgf_eq_self_of_add_eq_one ν h h1 pgf_extinctionProb
    exact .inr (le_antisymm hs1 (hq ▸ hqs))

/-- **The dual mean is subcritical.** Unless `ν` is the point mass at `1`, if the process survives
with positive probability, then the offspring generating function `f` has slope `f' q < 1` at the
extinction probability `q`. This is the mean offspring number of the process conditioned to die
out. -/
theorem deriv_pgf_extinctionProb_lt_one (h1 : ν {1} ≠ 1) (hq : ν.extinctionProb < 1) :
    deriv (pgf id ν) ν.extinctionProb < 1 := by
  have hq0 := extinctionProb_nonneg (ν := ν)
  rcases (ν.measure_singleton_add_measure_singleton_le zero_ne_one).lt_or_eq with h | h
  · -- by strict convexity, `f' q` is below the slope `(f 1 - f q) / (1 - q) = 1` of the chord
    have hd : DifferentiableAt ℝ (pgf id ν) ν.extinctionProb :=
      (analyticOnNhd_pgf ν _ ⟨by linarith, hq⟩).differentiableAt
    have := (strictConvexOn_pgf_of_add_lt_one ν h).deriv_lt_slope ⟨hq0, hq.le⟩
      ⟨zero_le_one, le_rfl⟩ hq hd
    rwa [slope_def_field, pgf_extinctionProb, pgf_one, probReal_univ,
      div_self (sub_ne_zero.2 hq.ne')] at this
  · exact absurd (eq_one_of_pgf_eq_self_of_add_eq_one ν h h1 pgf_extinctionProb) hq.ne

/-- **Criterion for extinction.** The extinction probability is `1` if and only if the mean
offspring number `m` is at most `1` and `ν` is not the point mass at `1`. An offspring law of
infinite mean has `m > 1`. -/
theorem extinctionProb_eq_one_iff : ν.extinctionProb = 1 ↔ ν.offspringMean ≤ 1 ∧ ν {1} ≠ 1 := by
  rw [← isLeast_pgf_eq_self_one_iff]
  exact ⟨fun h => h ▸ isLeast_extinctionProb, fun h => isLeast_extinctionProb.unique h⟩

/-- **Criterion for survival.** The extinction probability is less than `1` if and only if the
mean offspring number is greater than `1` or `ν` is the point mass at `1`. -/
theorem extinctionProb_lt_one_iff : ν.extinctionProb < 1 ↔ 1 < ν.offspringMean ∨ ν {1} = 1 := by
  rw [extinctionProb_le_one.lt_iff_ne, ne_eq, extinctionProb_eq_one_iff, not_and_or, not_le,
    not_not]

/-- **The survival probability as a root.** Unless `ν` is the point mass at `1`, a real
`ζ ∈ (0, 1]` solves `f (1 - ζ) = 1 - ζ`, where `f` is the offspring generating function, if and
only if the mean offspring number is greater than `1` and `ζ` is the survival probability `1 - q`.
The root `ζ = 0`, which exists for every `ν`, is excluded. -/
theorem mem_Ioc_and_pgf_one_sub_eq_iff (h1 : ν {1} ≠ 1) {ζ : ℝ} :
    ζ ∈ Ioc 0 1 ∧ pgf id ν (1 - ζ) = 1 - ζ ↔
      1 < ν.offspringMean ∧ ζ = 1 - ν.extinctionProb := by
  have hlt := (extinctionProb_lt_one_iff (ν := ν)).trans (or_iff_left h1)
  constructor
  · rintro ⟨⟨hζ0, hζ1⟩, hζ⟩
    -- `1 - ζ` is a fixed point of the generating function in `[0, 1)`, hence equal to `q`
    have hs1 : 1 - ζ < 1 := sub_lt_self 1 hζ0
    have hq := eq_extinctionProb_of_pgf_eq_self h1 (sub_nonneg.2 hζ1) hs1 hζ
    exact ⟨hlt.1 (hq ▸ hs1), by rw [← hq, sub_sub_cancel]⟩
  · rintro ⟨hm, rfl⟩
    refine ⟨⟨sub_pos.2 (hlt.2 hm), sub_le_self _ extinctionProb_nonneg⟩, ?_⟩
    rw [sub_sub_cancel, pgf_extinctionProb]

/-- A critical or subcritical offspring law other than the point mass at `1` charges `0`: its
population dies out, so some individual has no child. -/
theorem apply_singleton_zero_ne_zero_of_offspringMean_le_one (hm : ν.offspringMean ≤ 1)
    (h1 : ν {1} ≠ 1) : ν {0} ≠ 0 := fun h0 ↦
  zero_ne_one ((extinctionProb_eq_zero_iff.2 h0).symm.trans (extinctionProb_eq_one_iff.2 ⟨hm, h1⟩))

/-- If a critical or subcritical offspring law is not the point mass at `1`, the iterates of
its generating function at zero tend to `1`. -/
theorem _root_.TauCeti.Probability.tendsto_iterate_pgf_zero_nhds_one (hmean : ν.offspringMean ≤ 1)
  (h1 : ν {1} ≠ 1) : Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝 1) := by
  have hext : ν.extinctionProb = 1 := Measure.extinctionProb_eq_one_iff.2 ⟨hmean, h1⟩
  have ht := tendsto_iterate_pgf_zero ν
  rwa [← Measure.extinctionProb_eq_iSup, hext] at ht
/-- If a critical or subcritical offspring law has nonzero mean and is not the point mass at `1`,
the iterates of its generating function at zero tend to `1` from below. -/
theorem _root_.TauCeti.Probability.tendsto_iterate_pgf_zero_nhdsLT_one
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) :
    Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝[<] 1) := by
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_iterate_pgf_zero_nhds_one hm h1,
    .of_forall fun n ↦ (iterate_pgf_zero_mem_Ico hm0 n).2⟩

/-- For mean at most `1` and `ν ≠ δ₁`, the survival probability `1 - f^[j] 0` tends to `0`. -/
theorem _root_.TauCeti.Probability.tendsto_one_sub_iterate_pgf_zero (hmean : ν.offspringMean ≤ 1)
    (h1 : ν {1} ≠ 1) : Tendsto (fun j : ℕ => 1 - (pgf id ν)^[j] 0) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => 1 - (pgf id ν)^[j] 0) atTop (𝓝 (1 - 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_iterate_pgf_zero_nhds_one hmean h1)
  simpa using h
/-- For an offspring law of nonzero mean at most `1` and `ν ≠ δ₁`, the survival probabilities
`1 - f^[j] 0` tend to `0` from above. -/
theorem _root_.TauCeti.Probability.tendsto_one_sub_iterate_pgf_zero_nhdsGT_zero
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) :
    Tendsto (fun j : ℕ => 1 - (pgf id ν)^[j] 0) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact tendsto_one_sub_iterate_pgf_zero hm h1
  · exact Eventually.of_forall fun j => one_sub_iterate_pgf_zero_pos (ν := ν) hm0 j
/-- For an offspring law of nonzero mean, `pgf id ν` is strictly increasing on `[0, 1]`. -/
private theorem strictMonoOn_pgf_of_offspringMean_ne_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hm0 : ν.offspringMean ≠ 0) : StrictMonoOn (pgf id ν) (Icc (0 : ℝ) 1) := by
  have hpos : ∃ k : ℕ, 0 < k ∧ ν {k} ≠ 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    have hzero : ν {0}ᶜ = 0 := by
      rw [show ({0} : Set ℕ)ᶜ = ⋃ k : ℕ, ({k + 1} : Set ℕ) by
        ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion]
        exact ⟨fun hx => ⟨x - 1, by omega⟩, by rintro ⟨k, rfl⟩; omega⟩]
      exact measure_iUnion_null fun k => by
        by_contra hk; exact hcon (k + 1) ⟨Nat.succ_pos k, hk⟩
    exact hm0 (Measure.offspringMean_eq_zero_iff.2 hzero)
  obtain ⟨k, hk, hνk⟩ := hpos
  intro s hs t ht hst
  exact hasSum_lt (i := k) (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hst.le n)
      measureReal_nonneg) (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hst hs.1 hk.ne')
        (ENNReal.toReal_pos hνk (measure_ne_top ν _)))
    (hasSum_pgf ν (by rw [abs_of_nonneg hs.1]; exact hs.2))
    (hasSum_pgf ν (by rw [abs_of_nonneg ht.1]; exact ht.2))
/-- For an offspring law of nonzero mean with `ν {0} ≠ 0`, the survival probabilities
`s j = 1 - f^[j] 0` strictly decrease. -/
theorem _root_.TauCeti.Probability.one_sub_iterate_pgf_zero_succ_lt
    (hm0 : ν.offspringMean ≠ 0) (h0 : ν {0} ≠ 0) (j : ℕ) :
    1 - (pgf id ν)^[j + 1] 0 < 1 - (pgf id ν)^[j] 0 := by
  have hmono := strictMonoOn_pgf_of_offspringMean_ne_zero hm0
  have hlt : ∀ j : ℕ, (pgf id ν)^[j] 0 < (pgf id ν)^[j + 1] 0 := by
    intro j
    induction j with
    | zero =>
        rw [zero_add, Function.iterate_zero, Function.iterate_one, id_eq, pgf_zero,
          Measure.real_def]
        exact ENNReal.toReal_pos h0 (measure_ne_top ν _)
    | succ j ih =>
        simpa only [Function.iterate_succ_apply'] using
          hmono (iterate_pgf_zero_mem_Icc ν j) (iterate_pgf_zero_mem_Icc ν (j + 1)) ih
  linarith [hlt j]
/-- When every individual has exactly one child, the population never dies out. -/
@[simp]
theorem extinctionProb_dirac_one : (dirac 1 : Measure ℕ).extinctionProb = 0 :=
  extinctionProb_eq_zero_iff.2 (by simp)

/-- When every individual has no child, the population dies out after one generation. -/
@[simp]
theorem extinctionProb_dirac_zero : (dirac 0 : Measure ℕ).extinctionProb = 1 :=
  extinctionProb_eq_one_iff.2 ⟨by simp, by simp⟩

/-- **The extinction probability of binary splitting.** If every individual has two children with
probability `a` and none with probability `1 - a`, the process dies out with probability `1` for
`a ≤ 1 / 2` and `(1 - a) / a` for `a ≥ 1 / 2`. -/
theorem extinctionProb_bernoulliMeasure_two_zero (a : unitInterval) :
    (bernoulliMeasure 2 0 a).extinctionProb = (1 - a : ℝ) / max (a : ℝ) (1 - a) := by
  have ha0 := a.property.1
  have ha1 := a.property.2
  have hpgf (s : ℝ) : pgf id (bernoulliMeasure 2 0 a) s = a * s ^ 2 + (1 - a) := by
    simp [pgf_def, integral_bernoulliMeasure]
  have hm : 0 < max (a : ℝ) (1 - a) := by
    rcases ha0.eq_or_lt with h | h
    · simp [← h]
    · exact lt_max_of_lt_left h
  refine isLeast_extinctionProb.unique ⟨⟨div_nonneg (sub_nonneg.2 ha1) hm.le,
    (div_le_one hm).2 (le_max_right _ _), ?_⟩, ?_⟩
  · rw [hpgf]
    rcases max_cases (a : ℝ) (1 - a) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hm ⊢ <;> field_simp <;> ring
  · rintro s ⟨hs0, -, hs⟩
    rw [hpgf] at hs
    -- the fixed points are `1` and the root of `a s = 1 - a`
    have hfac : (s - 1) * (a * s - (1 - a)) = 0 := by linear_combination hs
    rw [div_le_iff₀ hm]
    rcases mul_eq_zero.1 hfac with h | h
    · rw [sub_eq_zero.1 h, one_mul]
      exact le_max_right _ _
    · nlinarith [le_max_left (a : ℝ) (1 - a)]

/-- In the range `a ≥ 1 / 2`, binary splitting dies out with probability `(1 - a) / a`. -/
theorem extinctionProb_bernoulliMeasure_two_zero_of_half_le {a : unitInterval}
    (ha : 1 / 2 ≤ (a : ℝ)) :
    (bernoulliMeasure 2 0 a).extinctionProb = (1 - a : ℝ) / a := by
  rw [extinctionProb_bernoulliMeasure_two_zero, max_eq_left (by linarith)]

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- A Galton–Watson process has died out by generation `n` with probability `f^[n] 0`. -/
theorem IsGaltonWatson.measureReal_eq_zero (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    μ.real {ω | Z n ω = 0} = (pgf id ν)^[n] 0 := by
  rw [isGaltonWatson_iff.1 h |>.measureReal_eq (p := fun x => x n = 0)
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const),
    measureReal_markovChainLaw_dirac_gwKernel_eq_zero, pow_one]

/-- A Galton–Watson process with offspring generating function `f` survives to generation `n`
with probability `1 - f^[n] 0`. -/
theorem IsGaltonWatson.measure_pos (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    μ {ω | 0 < Z n ω} = ENNReal.ofReal (1 - (pgf id ν)^[n] 0) := by
  have := h.isProbabilityMeasure
  have hnull : NullMeasurableSet {ω | Z n ω = 0} μ :=
    (h.hasLaw n).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have hcompl : {ω | 0 < Z n ω} = {ω | Z n ω = 0}ᶜ := by
    ext ω
    simp [Nat.pos_iff_ne_zero]
  rw [hcompl, prob_compl_eq_one_sub₀ hnull, ← ofReal_measureReal, h.measureReal_eq_zero,
    ENNReal.ofReal_sub _ (iterate_pgf_zero_mem_Icc ν n).1, ENNReal.ofReal_one]

/-- A Galton–Watson process with offspring generating function `f` survives to generation `n`
with real-valued probability `1 - f^[n] 0`. -/
theorem IsGaltonWatson.measureReal_pos (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    μ.real {ω | 0 < Z n ω} = 1 - (pgf id ν)^[n] 0 := by
  rw [measureReal_def, h.measure_pos,
    ENNReal.toReal_ofReal (sub_nonneg.2 (iterate_pgf_zero_mem_Icc ν n).2)]

/-- If the offspring mean is not zero, then for each generation `n`, a
Bienaymé–Galton–Watson process survives to generation `n` with positive probability:
`0 < P(Z n > 0)`. -/
theorem IsGaltonWatson.measureReal_pos_pos (h : IsGaltonWatson ν Z μ)
    (hm : ν.offspringMean ≠ 0) (n : ℕ) : 0 < μ.real {ω | 0 < Z n ω} := by
  rw [h.measureReal_pos]
  exact one_sub_iterate_pgf_zero_pos hm n

/-- A Bienaymé–Galton–Watson process has probability zero of surviving to generation `n` exactly
when `n ≠ 0` and the offspring mean is zero. -/
theorem IsGaltonWatson.measure_pos_eq_zero_iff (h : IsGaltonWatson ν Z μ) {n : ℕ} :
    μ {ω | 0 < Z n ω} = 0 ↔ n ≠ 0 ∧ ν.offspringMean = 0 := by
  have hlaw : μ {ω | 0 < Z n ω} = (ν.gwKernel ^ n) 1 {0}ᶜ := by
    simp only [Nat.pos_iff_ne_zero]
    exact (h.hasLaw n).measure_eq (measurableSet_singleton 0).compl
  rw [hlaw, ← offspringMean_eq_zero_iff, offspringMean_def, lintegral_gwKernel_pow_apply,
    Nat.cast_one, one_mul, pow_eq_zero_iff', and_comm]

/-- If the offspring mean is not zero, the law of a Galton–Watson process conditioned on survival
to generation `n` is a probability measure. -/
theorem IsGaltonWatson.isProbabilityMeasure_cond_pos (h : IsGaltonWatson ν Z μ)
    (hm : ν.offspringMean ≠ 0) (n : ℕ) :
    IsProbabilityMeasure (μ[|{ω | 0 < Z n ω}]) := by
  have := h.isProbabilityMeasure
  exact ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦
    hm (h.measure_pos_eq_zero_iff.mp h0).2

/-- On the closed unit disc of `𝕜 = ℝ` or `ℂ`, the integral of `w ^ Z n` over survival to
generation `n` is `f^[n] w - f^[n] 0`, where `f w = ∫ k, w ^ k ∂ν` is the offspring generating
function. At `w = 1` this is the survival probability `1 - f^[n] 0`, read in `𝕜`. -/
theorem IsGaltonWatson.setIntegral_pow_pos {𝕜 : Type*} [RCLike 𝕜] (h : IsGaltonWatson ν Z μ)
    (n : ℕ) {w : 𝕜} (hw : ‖w‖ ≤ 1) :
    ∫ ω in {ω | 0 < Z n ω}, w ^ Z n ω ∂μ =
      (fun z : 𝕜 ↦ ∫ k, z ^ k ∂ν)^[n] w - (fun z : 𝕜 ↦ ∫ k, z ^ k ∂ν)^[n] 0 := by
  have := h.isProbabilityMeasure
  have hZ := (h.hasLaw n).aemeasurable
  have hA : NullMeasurableSet {ω | 0 < Z n ω} μ := hZ.nullMeasurable measurableSet_Ioi
  -- Since `0 ^ Z n` is the indicator of extinction, `w ^ Z n - 0 ^ Z n` is `w ^ Z n` on survival.
  rw [← h.integral_pow_eq_iterate n hw, ← h.integral_pow_eq_iterate n (w := (0 : 𝕜)) (by simp),
    ← integral_sub (integrable_pow_of_norm_le_one hZ hw)
      (integrable_pow_of_norm_le_one hZ (by simp)), ← integral_indicator₀ hA]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  rcases (Z n ω).eq_zero_or_pos with h0 | h0
  · simp [h0]
  · simp [h0, h0.ne']

/-- A Galton–Watson process with offspring generating function `f w = ∫ k, w ^ k ∂ν` survives to
generation `n` with probability `1 - f^[n] 0`, read in `𝕜 = ℝ` or `ℂ`. -/
theorem IsGaltonWatson.ofReal_measureReal_pos {𝕜 : Type*} [RCLike 𝕜]
    (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    (μ.real {ω | 0 < Z n ω} : 𝕜) = 1 - (fun z : 𝕜 ↦ ∫ k, z ^ k ∂ν)^[n] 0 := by
  simpa [Function.iterate_fixed (f := fun z : 𝕜 ↦ ∫ k, z ^ k ∂ν) (x := 1) (by simp),
    RCLike.real_smul_eq_coe_mul] using h.setIntegral_pow_pos n (w := (1 : 𝕜)) (by simp)

/-- On the closed unit disc of `𝕜 = ℝ` or `ℂ`, the generating function of generation `n` of a
Galton–Watson process conditioned on survival to generation `n` is
`(f^[n] w - f^[n] 0) / (1 - f^[n] 0)`, where `f w = ∫ k, w ^ k ∂ν` is the offspring generating
function. If survival to generation `n` has probability zero, both sides are `0`. -/
theorem IsGaltonWatson.integral_pow_cond_pos {𝕜 : Type*} [RCLike 𝕜] (h : IsGaltonWatson ν Z μ)
    (n : ℕ) {w : 𝕜} (hw : ‖w‖ ≤ 1) :
    ∫ ω, w ^ Z n ω ∂μ[|{ω | 0 < Z n ω}] =
      ((fun z : 𝕜 ↦ ∫ k, z ^ k ∂ν)^[n] w - (fun z : 𝕜 ↦ ∫ k, z ^ k ∂ν)^[n] 0) /
        (1 - (fun z : 𝕜 ↦ ∫ k, z ^ k ∂ν)^[n] 0) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, h.setIntegral_pow_pos n hw,
    ← h.ofReal_measureReal_pos (𝕜 := 𝕜) n, ENNReal.toReal_inv, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_inv, div_eq_inv_mul, measureReal_def]

/-- A Galton–Watson process dies out with probability `ν.extinctionProb`. -/
theorem IsGaltonWatson.measureReal_exists_eq_zero (h : IsGaltonWatson ν Z μ) :
    μ.real {ω | ∃ n, Z n ω = 0} = ν.extinctionProb := by
  have measurableSet_exists_apply_eq_zero : MeasurableSet {x : ℕ → ℕ | ∃ n, x n = 0} := by
    rw [ofPred_exists]
    exact .iUnion fun n => measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  rw [isGaltonWatson_iff.1 h |>.measureReal_eq (p := fun x => ∃ n, x n = 0)
    measurableSet_exists_apply_eq_zero, extinctionProb_def]

/-- The probabilities that a Galton–Watson process has died out by generation `n` converge to its
extinction probability. -/
theorem IsGaltonWatson.tendsto_measureReal_eq_zero (h : IsGaltonWatson ν Z μ) :
    Tendsto (fun n => μ.real {ω | Z n ω = 0}) atTop (𝓝 ν.extinctionProb) := by
  simp only [h.measureReal_eq_zero, extinctionProb_eq_iSup]
  exact tendsto_iterate_pgf_zero ν

end Process

end MeasureTheory.Measure
