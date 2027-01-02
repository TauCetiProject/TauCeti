/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Process.Markov.Chain
public import Mathlib.NumberTheory.FrobeniusNumber
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Integral.Bochner.StrictMono
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.NumberTheory.FrobeniusNumber

/-!
# The generation kernel of a Galton–Watson process

An offspring law is a measure `ν` on `ℕ`: each individual of a generation independently has a
number of children with law `ν`, and these children form the next generation. This file defines
the mean `MeasureTheory.Measure.offspringMean ν` of an offspring law, taken in `[0, ∞]` as a lower
integral so that it exists for every law, its span `MeasureTheory.Measure.offspringSpan ν`, the
largest integer dividing every value it charges, and the transition kernel
`MeasureTheory.Measure.gwKernel ν` of the number of individuals, which sends a generation of `n`
individuals to the `n`-fold convolution power of `ν`. For a probability measure `ν` it is a Markov
kernel, the kernel of the Galton–Watson branching process.

The results are the branching property of the kernel, of all its powers and of the path law of the
chain, `0` being absorbing, and the generating function of one generation. Together with the shape
of the offspring generating function on `[0, 1]` (`TauCeti.Probability.convexOn_pgf`,
`TauCeti.Probability.tendsto_ofReal_deriv_pgf_nhdsLT_one`), they are the inputs of the analysis of
the moments and the extinction of the process.

## Main definitions

* `MeasureTheory.Measure.offspringMean ν`: the mean `∑ k, k ν {k}` in `[0, ∞]`.
* `MeasureTheory.Measure.offspringSpan ν`: the largest `d` dividing every `k` with `ν {k} ≠ 0`,
  with the junk value `0` when `ν` charges no `k ≠ 0`.
* `MeasureTheory.Measure.gwKernel ν`: the kernel `n ↦ ν.convolutionPower n` on `ℕ`.

## Main results

* `MeasureTheory.Measure.offspringSpan_eq_setGcd`: the span is the `Nat.setGcd` of the charged
  values.
* `MeasureTheory.Measure.dvd_offspringSpan_iff`: `d` divides the span exactly when it divides every
  charged value, so the span is the greatest common divisor of the charged values.
* `MeasureTheory.Measure.eventually_dvd_offspringSpan`: the span is already determined by the
  charged values up to a finite level.
* `MeasureTheory.Measure.offspringSpan_pos_of_offspringMean_ne_zero`: the span of a law of nonzero
  mean is positive, so the numbers `d * j + 1`, for `d` the span, tend to infinity
  (`MeasureTheory.Measure.tendsto_offspringSpan_mul_add_one`).
* `MeasureTheory.Measure.offspringSpan_dvd_of_convolutionPower_ne_zero`: the span divides every
  value charged by a sum of independent offspring numbers.
* `MeasureTheory.Measure.eventually_convolutionPower_offspringSpan_mul_ne_zero`: if `ν` charges `0`,
  then the sum of `n` independent offspring numbers is `n` with positive probability, for every
  large multiple `n` of the span.
* `MeasureTheory.Measure.offspringMean_eq_zero_iff`: the mean is zero exactly when the law gives
  zero mass to positive offspring.
* `MeasureTheory.Measure.offspringMean_add`, `MeasureTheory.Measure.offspringMean_smul`: the mean
  is linear in the law.
* `MeasureTheory.Measure.integrable_natCast_of_offspringMean_eq_one`,
  `MeasureTheory.Measure.integral_natCast_eq_one_of_offspringMean_eq_one`: for a critical law the
  number of offspring is integrable, with real mean `1`.
* `MeasureTheory.Measure.eq_dirac_zero_of_offspringMean_eq_zero`: a probability offspring law of
  mean zero is the point mass at zero.
* `MeasureTheory.Measure.eq_dirac_one_of_offspringMean_le_one`: a probability offspring law of
  mean at most one that does not charge zero is the point mass at one.
* `MeasureTheory.Measure.offspringSpan_eq_zero_iff_offspringMean_eq_zero`: the span is zero exactly
  when the mean is zero.
* `MeasureTheory.Measure.exists_two_le_of_offspringMean_eq_one`: a critical law other than the point
  mass at `1` charges some `k ≥ 2`.
* `MeasureTheory.Measure.gwKernel_one`: one individual has offspring with law `ν`.
* `MeasureTheory.Measure.gwKernel_add`, `MeasureTheory.Measure.gwKernel_pow_apply_add`: the
  branching property, `κ (j + k) = κ j ∗ κ k` for the kernel `κ` and all its powers.
* `MeasureTheory.Measure.gwKernel_pow_apply`: after `n` generations, `j` individuals have the
  descendants of `j` independent individuals.
* `MeasureTheory.Measure.gwKernel_pow_apply_zero`: the state `0` is absorbing.
* `MeasureTheory.Measure.ae_mul_le_gwKernel`, `MeasureTheory.Measure.ae_pow_mul_le_gwKernel_pow`: if
  every individual has at least `b` children, then `j` individuals have at least `b * j` children,
  and at least `b ^ n * j` descendants after `n` generations.
* `MeasureTheory.Measure.bind_convolutionPower_real_singleton`: the masses of the sum of a random
  number of independent offspring numbers, as a finite sum if every individual has at least `b > 0`
  children.
* `MeasureTheory.Measure.markovChainLaw_conv_gwKernel`,
  `MeasureTheory.Measure.markovChainLaw_dirac_add_gwKernel`: the branching property of the path
  law, the chain started from `j + k` individuals being the sum of independent chains started from
  `j` and from `k`.
* `MeasureTheory.Measure.pgf_gwKernel`: the generating function of the offspring of `n`
  individuals is `f s ^ n`, where `f` is the generating function of `ν`;
  `MeasureTheory.Measure.integral_pow_gwKernel` is the same identity at a point of `ℝ` or `ℂ`.
* `TauCeti.Probability.pgf_lt_one_of_offspringMean_ne_zero`,
  `TauCeti.Probability.iterate_pgf_zero_mem_Ico`,
  `TauCeti.Probability.one_sub_iterate_pgf_zero_pos`,
  `TauCeti.Probability.one_sub_iterate_pgf_zero_succ_lt`: for an offspring law of nonzero mean,
  `f s < 1` for `|s| < 1`, the iterates `f^[n] 0` lie in `[0, 1)`, `1 - f^[n] 0` is positive, and
  it strictly decreases when `ν {0} ≠ 0`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), (3.3), p. 7 (the span of an offspring law).
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Section 5.1.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press
  (2019), Section 4.3.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ν : Measure ℕ}

/-- The mean of an offspring law `ν` on `ℕ`, the lower integral `∑ k, k ν {k}`, taken in `[0, ∞]`
so that it is defined for every law. -/
def offspringMean (ν : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k, (k : ℝ≥0∞) ∂ν

theorem offspringMean_def (ν : Measure ℕ) : ν.offspringMean = ∫⁻ k, (k : ℝ≥0∞) ∂ν := (rfl)

/-- The mean of an offspring law is zero exactly when the law gives zero mass to positive
offspring. -/
theorem offspringMean_eq_zero_iff : ν.offspringMean = 0 ↔ ν {0}ᶜ = 0 := by
  rw [offspringMean_def, lintegral_eq_zero_iff (by fun_prop), measure_eq_zero_iff_ae_notMem]
  constructor <;> intro h <;> filter_upwards [h] with k hk <;> simpa using hk

/-- The mean of an offspring law is the sum of its masses weighted by the number of offspring. -/
theorem offspringMean_eq_tsum (ν : Measure ℕ) : ν.offspringMean = ∑' k : ℕ, k * ν {k} := by
  rw [offspringMean_def, lintegral_countable']

/-- The zero measure has mean `0`. -/
@[simp]
theorem offspringMean_zero : (0 : Measure ℕ).offspringMean = 0 := by
  rw [offspringMean_def, lintegral_zero_measure]

/-- The point mass at `n` has mean `n`. -/
@[simp]
theorem offspringMean_dirac (n : ℕ) : (dirac n).offspringMean = n := by
  rw [offspringMean_def, lintegral_dirac]

/-- The offspring mean is additive in the law. -/
@[simp]
theorem offspringMean_add (μ ν : Measure ℕ) :
    (μ + ν).offspringMean = μ.offspringMean + ν.offspringMean := by
  simp only [offspringMean_def, lintegral_add_measure]

/-- The offspring mean commutes with scaling the law. With
`MeasureTheory.Measure.offspringMean_add` it computes the mean of a mixture. -/
@[simp]
theorem offspringMean_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (c : R) (ν : Measure ℕ) : (c • ν).offspringMean = c • ν.offspringMean := by
  simp only [offspringMean_def, lintegral_smul_measure]

/-- A probability offspring law of mean zero is the point mass at zero. -/
theorem eq_dirac_zero_of_offspringMean_eq_zero [IsProbabilityMeasure ν]
    (hm : ν.offspringMean = 0) : ν = dirac 0 := by
  apply Measure.eq_dirac_of_measure_singleton_eq_one
  exact (prob_compl_eq_zero_iff (measurableSet_singleton 0)).1 (offspringMean_eq_zero_iff.1 hm)

/-- A probability offspring law of mean at most one that does not charge zero is the point mass at
one. -/
theorem eq_dirac_one_of_offspringMean_le_one [IsProbabilityMeasure ν]
    (hm : ν.offspringMean ≤ 1) (h0 : ν {0} = 0) : ν = dirac 1 := by
  have h1 : ∀ᵐ k : ℕ ∂ν, (1 : ℝ≥0∞) ≤ k := ae_iff_of_countable.2 fun k hk ↦ by
    have : k ≠ 0 := by rintro rfl; exact hk h0
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hae : (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[ν] fun k : ℕ ↦ (k : ℝ≥0∞) :=
    ae_eq_of_ae_le_of_lintegral_le h1 (by simp) (by fun_prop)
      (by simpa [offspringMean_def] using hm)
  refine eq_dirac_of_measure_singleton_eq_one ((prob_compl_eq_zero_iff .of_discrete).1 ?_)
  refine measure_mono_null (fun k hk ↦ ?_) (ae_iff.1 hae)
  simpa [eq_comm] using hk

/-- A critical offspring law other than the point mass at `1` charges some `k ≥ 2`. -/
theorem exists_two_le_of_offspringMean_eq_one (hcrit : ν.offspringMean = 1)
    (h1 : ν {1} ≠ 1) : ∃ k, 2 ≤ k ∧ ν {k} ≠ 0 := by
  by_contra! h
  refine h1 ?_
  rw [offspringMean_eq_tsum, tsum_eq_single 1 fun k hk ↦ ?_] at hcrit
  · simpa using hcrit
  · obtain rfl | hk2 : k = 0 ∨ 2 ≤ k := by omega
    · simp
    · rw [h k hk2, mul_zero]

/-- When the number of offspring is integrable, the mean is its real integral. -/
theorem offspringMean_eq_ofReal_integral (h : Integrable (fun k : ℕ => (k : ℝ)) ν) :
    ν.offspringMean = ENNReal.ofReal (∫ k, (k : ℝ) ∂ν) := by
  rw [offspringMean_def, ofReal_integral_eq_lintegral_ofReal h
    (Filter.Eventually.of_forall fun k => Nat.cast_nonneg k)]
  simp

/-- The real integral of the identity on `ℕ` is the real part of its lower integral in `[0, ∞]`.
No integrability is needed: if the lower integral is infinite, both sides are the junk value `0`. -/
theorem integral_natCast_eq_toReal_lintegral (ν : Measure ℕ) :
    ∫ k, (k : ℝ) ∂ν = (∫⁻ k, (k : ℝ≥0∞) ∂ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k => Nat.cast_nonneg k)
    (measurable_of_countable _).aestronglyMeasurable]
  simp

/-- An offspring law of mean `1` has real mean `1`. -/
theorem integral_natCast_eq_one_of_offspringMean_eq_one (h : ν.offspringMean = 1) :
    ∫ k, (k : ℝ) ∂ν = 1 := by
  rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, h, ENNReal.toReal_one]

/-- The mean of an offspring law is finite exactly when the number of offspring is integrable. -/
theorem offspringMean_lt_top_iff : ν.offspringMean < ∞ ↔ Integrable (fun k : ℕ => (k : ℝ)) ν := by
  rw [offspringMean_def, Integrable, hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun k => Nat.cast_nonneg k)]
  simp [Measurable.aestronglyMeasurable (measurable_of_countable _)]

/-- For an offspring law of mean `1` the number of offspring is integrable. -/
theorem integrable_natCast_of_offspringMean_eq_one (h : ν.offspringMean = 1) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
  offspringMean_lt_top_iff.1 (h ▸ ENNReal.one_lt_top)

/-- The span of an offspring law `ν` on `ℕ`: the largest `d` dividing every `k` with `ν {k} ≠ 0`.
When `ν` charges no `k ≠ 0` (for instance `ν = δ₀`, or `ν = 0`), every `d` qualifies and the
supremum takes the junk value `0`. For a law charging `0` and some `k ≠ 0` it is also the largest
`d` dividing every difference of charged values; for other laws the two can differ (the law
uniform on `{1, 3}` has span `1`, and its charged values differ by multiples of `2`). -/
def offspringSpan (ν : Measure ℕ) : ℕ :=
  sSup {d : ℕ | ∀ k : ℕ, ν {k} ≠ 0 → d ∣ k}

theorem offspringSpan_def (ν : Measure ℕ) :
    ν.offspringSpan = sSup {d : ℕ | ∀ k : ℕ, ν {k} ≠ 0 → d ∣ k} := (rfl)

/-- The span of `ν` is the greatest common divisor `Nat.setGcd` of the values `ν` charges. -/
theorem offspringSpan_eq_setGcd (ν : Measure ℕ) :
    ν.offspringSpan = Nat.setGcd {k : ℕ | ν {k} ≠ 0} := by
  rw [offspringSpan_def, Nat.setGcd_eq_sSup]
  simp only [Set.mem_ofPred_eq]

/-- A natural number divides the span of `ν` exactly when it divides every value charged by `ν`.
No hypothesis is needed: when `ν` charges no `k ≠ 0`, both sides hold for every `d`. -/
theorem dvd_offspringSpan_iff {d : ℕ} : d ∣ ν.offspringSpan ↔ ∀ k : ℕ, ν {k} ≠ 0 → d ∣ k := by
  rw [offspringSpan_eq_setGcd, Nat.dvd_setGcd_iff]
  simp only [Set.mem_ofPred_eq]

/-- The span of `ν` divides every value charged by `ν`. -/
theorem offspringSpan_dvd {k : ℕ} (hk : ν {k} ≠ 0) : ν.offspringSpan ∣ k := by
  rw [offspringSpan_eq_setGcd]
  exact Nat.setGcd_dvd_of_mem hk

/-- The span of `ν` is `0` exactly when `ν` charges no `k ≠ 0`. -/
theorem offspringSpan_eq_zero_iff : ν.offspringSpan = 0 ↔ ∀ k : ℕ, ν {k} ≠ 0 → k = 0 := by
  simp only [offspringSpan_eq_setGcd, Nat.setGcd_eq_zero_iff, Set.subset_def,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]

/-- The span of `ν` is `0` exactly when its mean is `0`. -/
theorem offspringSpan_eq_zero_iff_offspringMean_eq_zero :
    ν.offspringSpan = 0 ↔ ν.offspringMean = 0 := by
  rw [offspringSpan_eq_zero_iff, offspringMean_eq_zero_iff,
    measure_null_iff_singleton (Set.to_countable _)]
  exact forall_congr' fun k ↦ not_imp_comm

/-- The span of `ν` is positive when `ν` charges some `k ≠ 0`. -/
theorem offspringSpan_pos {k : ℕ} (hk0 : k ≠ 0) (hk : ν {k} ≠ 0) : 0 < ν.offspringSpan :=
  Nat.pos_of_dvd_of_pos (offspringSpan_dvd hk) (Nat.pos_of_ne_zero hk0)

/-- The span of an offspring law of nonzero mean is positive. -/
theorem offspringSpan_pos_of_offspringMean_ne_zero (hm : ν.offspringMean ≠ 0) :
    0 < ν.offspringSpan :=
  Nat.pos_of_ne_zero (offspringSpan_eq_zero_iff_offspringMean_eq_zero.not.2 hm)

/-- For an offspring law of nonzero mean and span `d`, the numbers `d * j + 1` tend to infinity with
`j`. These are the possible numbers of vertices of a finite Bienaymé–Galton–Watson tree. -/
theorem tendsto_offspringSpan_mul_add_one (hm : ν.offspringMean ≠ 0) :
    Filter.Tendsto (fun j : ℕ ↦ ν.offspringSpan * j + 1) Filter.atTop Filter.atTop :=
  (Filter.tendsto_add_atTop_nat 1).comp
    (Filter.tendsto_id.const_mul_atTop' (offspringSpan_pos_of_offspringMean_ne_zero hm))

/-- The point mass at `n` has span `n`. -/
@[simp]
theorem offspringSpan_dirac (n : ℕ) : (dirac n).offspringSpan = n := by
  apply Nat.dvd_antisymm
  · exact offspringSpan_dvd (by simp)
  · rw [dvd_offspringSpan_iff]
    intro k hk
    obtain rfl : n = k := by simpa using hk
    exact dvd_rfl

/-- The span of `ν` is already determined by the values `ν` charges up to some level: for all
large `K`, every `e` dividing each charged `k ≤ K` divides the span. -/
theorem eventually_dvd_offspringSpan :
    ∀ᶠ K : ℕ in Filter.atTop, ∀ e : ℕ, (∀ k ≤ K, ν {k} ≠ 0 → e ∣ k) → e ∣ ν.offspringSpan := by
  rw [offspringSpan_eq_setGcd]
  filter_upwards [Nat.eventually_dvd_setGcd {k : ℕ | ν {k} ≠ 0}] with K hK e he
  exact hK e fun k hk hkK ↦ he k hkK hk

/-- The span of `ν` divides every value charged by the sum of `n` independent offspring numbers of
law `ν`. -/
theorem offspringSpan_dvd_of_convolutionPower_ne_zero {n s : ℕ}
    (h : ν.convolutionPower n {s} ≠ 0) : ν.offspringSpan ∣ s := by
  have hν : ∀ᵐ k ∂ν, k ∈ {s | ν.offspringSpan ∣ s} :=
    ae_iff_of_countable.2 fun _ ↦ offspringSpan_dvd
  refine ae_iff_of_countable.1 (ae_mem_convolutionPower_of_ae_mem .of_discrete (dvd_zero _) ?_ hν n)
    s h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact dvd_add ha hb

/-- If `ν` charges `0`, then for every large multiple `n` of the span of `ν` the sum of `n`
independent offspring numbers of law `ν` is `n` with positive probability. -/
theorem eventually_convolutionPower_offspringSpan_mul_ne_zero (h0 : ν {0} ≠ 0) :
    ∀ᶠ j : ℕ in Filter.atTop,
      ν.convolutionPower (ν.offspringSpan * j) {ν.offspringSpan * j} ≠ 0 := by
  obtain hd | hd := eq_or_ne ν.offspringSpan 0
  · simp [hd]
  -- The `n` with `P(S n = n) > 0` form a submonoid that contains the values charged by `ν`.
  let H : AddSubmonoid ℕ :=
    { carrier := {n | ν.convolutionPower n {n} ≠ 0}
      zero_mem' := by simp
      add_mem' := fun {m n} hm hn ↦ ((pos_iff_ne_zero.2 (mul_ne_zero hm hn)).trans_le
        (convolutionPower_apply_singleton_mul_convolutionPower_apply_singleton_le ν m n m n)).ne' }
  have hH : AddSubmonoid.closure {k : ℕ | ν {k} ≠ 0} ≤ H := by
    refine AddSubmonoid.closure_le.2 fun k hk ↦ ?_
    obtain rfl | hk0 := Nat.eq_zero_or_pos k
    · exact H.zero_mem
    -- One offspring number equal to `k` and `k - 1` equal to `0` add up to `k`.
    have hz := apply_singleton_pow_le_convolutionPower ν (k - 1) 0
    have h :=
      convolutionPower_apply_singleton_mul_convolutionPower_apply_singleton_le ν 1 (k - 1) k 0
    rw [convolutionPower_one, add_zero, Nat.add_sub_cancel' hk0] at h
    rw [smul_zero] at hz
    exact ((pos_iff_ne_zero.2 (mul_ne_zero hk (pow_ne_zero _ h0))).trans_le
      ((mul_le_mul_right hz _).trans h)).ne'
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge {k : ℕ | ν {k} ≠ 0}
  filter_upwards [Filter.eventually_ge_atTop N] with j hj
  refine hH (hN _ (hj.trans (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hd))) ?_)
  rw [← offspringSpan_eq_setGcd]
  exact dvd_mul_right _ _

/-- A nonzero offspring mean makes the PGF strictly below one on `(-1, 1)`. -/
theorem _root_.TauCeti.Probability.pgf_lt_one_of_offspringMean_ne_zero [IsProbabilityMeasure ν]
    (hm : ν.offspringMean ≠ 0) {s : ℝ} (hs : |s| < 1) :
    pgf id ν s < 1 := by
  have hint : Integrable (fun k : ℕ ↦ s ^ k) ν :=
    integrable_pow_of_abs_le_one (μ := ν) (X := id) aemeasurable_id hs.le
  have hmass : ν {k | k ≠ 0} ≠ 0 := mt offspringMean_eq_zero_iff.2 hm
  have hsNorm : ‖s‖ < 1 := by simpa only [Real.norm_eq_abs] using hs
  have hsBall : s ∈ Metric.closedBall (0 : ℝ) 1 := mem_closedBall_zero_iff.mpr hsNorm.le
  have hle (k : ℕ) : s ^ k ≤ 1 :=
    (Real.le_norm_self _).trans ((TauCeti.norm_pow_le_of_mem_closedBall hsBall k).trans_eq
      (one_pow k))
  have hlt : ∃ᵐ k ∂ν, s ^ k < 1 := (frequently_ae_iff.2 hmass).mono fun k hk ↦
    (Real.le_norm_self _).trans_lt (TauCeti.norm_pow_lt_one hsNorm hk)
  have h := integral_strict_mono_of_ae_le_of_frequently_ae_lt hint (integrable_const 1)
    (.of_forall hle) hlt
  rwa [← pgf_def, integral_const, probReal_univ, one_smul] at h

/-- For an offspring law of nonzero mean, the iterates `f^[n] 0` of its generating function lie in
`[0, 1)`. -/
theorem _root_.TauCeti.Probability.iterate_pgf_zero_mem_Ico [IsProbabilityMeasure ν]
    (hm : ν.offspringMean ≠ 0) (n : ℕ) : (pgf id ν)^[n] 0 ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨(iterate_pgf_zero_mem_Icc ν n).1, ?_⟩
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact pgf_lt_one_of_offspringMean_ne_zero hm
      (abs_lt.mpr ⟨by linarith [(iterate_pgf_zero_mem_Icc ν n).1], ih⟩)

/-- For an offspring law of nonzero mean, `1 - f^[n] 0` is positive. -/
theorem _root_.TauCeti.Probability.one_sub_iterate_pgf_zero_pos [IsProbabilityMeasure ν]
    (hm : ν.offspringMean ≠ 0) (n : ℕ) : 0 < 1 - (pgf id ν)^[n] 0 :=
  sub_pos.2 (iterate_pgf_zero_mem_Ico hm n).2

/-- For an offspring law of nonzero mean, `pgf id ν` is strictly increasing on `[0, 1]`. -/
private theorem strictMonoOn_pgf_of_offspringMean_ne_zero [IsProbabilityMeasure ν]
    (hm0 : ν.offspringMean ≠ 0) : StrictMonoOn (pgf id ν) (Set.Icc (0 : ℝ) 1) := by
  have hpos : ∃ k : ℕ, 0 < k ∧ ν {k} ≠ 0 := by
    by_contra hcon; rw [not_exists] at hcon
    have hzero : ν {0}ᶜ = 0 := by
      rw [show ({0} : Set ℕ)ᶜ = ⋃ k : ℕ, ({k + 1} : Set ℕ) by
        ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion]
        exact ⟨fun hx => ⟨x - 1, by omega⟩, by rintro ⟨k, rfl⟩; omega⟩]
      exact measure_iUnion_null fun k => by
        by_contra hk; exact hcon (k + 1) ⟨Nat.succ_pos k, hk⟩
    exact hm0 (Measure.offspringMean_eq_zero_iff.2 hzero)
  obtain ⟨k, hk, hνk⟩ := hpos; intro s hs t ht hst
  exact hasSum_lt (i := k) (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hst.le n)
      measureReal_nonneg) (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hst hs.1 hk.ne')
        (ENNReal.toReal_pos hνk (measure_ne_top ν _)))
    (hasSum_pgf ν (by rw [abs_of_nonneg hs.1]; exact hs.2))
    (hasSum_pgf ν (by rw [abs_of_nonneg ht.1]; exact ht.2))

/-- For an offspring law of nonzero mean with `ν {0} ≠ 0`, the survival probabilities
`s j = 1 - f^[j] 0` strictly decrease. -/
theorem _root_.TauCeti.Probability.one_sub_iterate_pgf_zero_succ_lt [IsProbabilityMeasure ν]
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
/-- The generation kernel of the Galton–Watson process with offspring law `ν`: from a generation
of `n` individuals, each of whom has offspring independently with law `ν`, the next generation has
the law of the `n`-fold convolution power of `ν`. -/
def gwKernel (ν : Measure ℕ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n => ν.convolutionPower n

@[simp]
theorem gwKernel_apply (ν : Measure ℕ) (n : ℕ) : ν.gwKernel n = ν.convolutionPower n := (rfl)

instance [IsProbabilityMeasure ν] : IsMarkovKernel ν.gwKernel :=
  ⟨fun n => by rw [gwKernel_apply]; infer_instance⟩

instance (n : ℕ) : SFinite (ν.gwKernel n) := by
  rw [gwKernel_apply]; infer_instance

/-- If every individual has exactly `m` children, `n` individuals have `n * m` children. -/
theorem gwKernel_dirac (m n : ℕ) : (dirac m).gwKernel n = dirac (n * m) := by
  rw [gwKernel_apply, convolutionPower_dirac, smul_eq_mul]

/-- An empty population has no offspring. -/
theorem gwKernel_zero : ν.gwKernel 0 = dirac 0 := by
  rw [gwKernel_apply, convolutionPower_zero]

/-- A single individual has offspring with law `ν`. -/
theorem gwKernel_one [SFinite ν] : ν.gwKernel 1 = ν := by
  rw [gwKernel_apply, convolutionPower_one]

/-- The branching property of one generation: the offspring of `j + k` individuals have the law of
the sum of independent offspring of `j` and of `k` individuals. -/
theorem gwKernel_add (j k : ℕ) : ν.gwKernel (j + k) = ν.gwKernel j ∗ ν.gwKernel k := by
  simp only [gwKernel_apply, convolutionPower_add]

/-- The branching property after `n` generations: the descendants in generation `n` of `j + k`
individuals have the law of the sum of independent descendants of `j` and of `k` individuals. -/
theorem gwKernel_pow_apply_add (n j k : ℕ) :
    (ν.gwKernel ^ n) (j + k) = (ν.gwKernel ^ n) j ∗ (ν.gwKernel ^ n) k := by
  induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    simp only [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
    rw [ih, bind_conv_bind (K := ν.gwKernel) gwKernel_add]

/-- The state `0` is absorbing: a population with no individuals stays extinct. -/
@[simp]
theorem gwKernel_pow_apply_zero (n : ℕ) : (ν.gwKernel ^ n) 0 = dirac 0 :=
  Kernel.pow_apply_eq_dirac_of_apply_eq_dirac gwKernel_zero n

/-- After `n` generations, the descendants of `j` individuals have the law of the sum of `j`
independent copies of the descendants of one individual. -/
theorem gwKernel_pow_apply (n j : ℕ) :
    (ν.gwKernel ^ n) j = ((ν.gwKernel ^ n) 1).convolutionPower j := by
  induction j with
  | zero => simp
  | succ j ih => rw [gwKernel_pow_apply_add, ih, convolutionPower_succ]

/-- One more generation: summing as many independent offspring numbers of law `ν` as there are
descendants of `j` individuals in generation `n` gives their descendants in generation `n + 1`. -/
theorem gwKernel_pow_apply_bind_convolutionPower (n j : ℕ) :
    ((ν.gwKernel ^ n) j).bind ν.convolutionPower = (ν.gwKernel ^ (n + 1)) j := by
  rw [Nat.add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply]
  exact bind_congr_right (.of_forall fun k ↦ (gwKernel_apply ν k).symm)

/-- If every individual has at least `b` children, then `j` individuals have at least `b * j`
children. -/
theorem ae_mul_le_gwKernel {b : ℕ} (h : ∀ᵐ k ∂ν, b ≤ k) (j : ℕ) :
    ∀ᵐ t ∂ν.gwKernel j, b * j ≤ t := by
  rw [gwKernel_apply]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [convolutionPower_succ]
    refine ae_mem_conv_of_ae_mem (S := Set.Ici (b * j)) (T := Set.Ici b)
      (C := Set.Ici (b * (j + 1))) .of_discrete ?_ ih h
    exact Set.add_subset_iff.2 fun x hx y hy ↦ (mul_add_one b j).trans_le (add_le_add hx hy)

/-- **The masses of a random sum.** Let `N` have law `ρ` and be independent of a sequence of
independent variables of law `ν`. The mass at `t` of the law of the sum of the first `N` of them is
a sum over the values `c` of `N`. If the variables are at least `b > 0`, then only the `c` with
`c ≤ t / b` contribute. -/
theorem bind_convolutionPower_real_singleton [SigmaFinite ν] {b : ℕ} (hb : 0 < b)
    (h : ∀ᵐ k ∂ν, b ≤ k) (ρ : Measure ℕ) [SigmaFinite ρ] (t : ℕ) :
    (ρ.bind ν.convolutionPower).real {t} =
      ∑ c ∈ Finset.range (t / b + 1), ρ.real {c} * (ν.gwKernel c).real {t} := by
  have hzero (c : ℕ) (hc : c ∉ Finset.range (t / b + 1)) : ν.convolutionPower c {t} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (ae_mul_le_gwKernel h c))
    obtain rfl : x = t := hx
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hb, mul_comm] at hc
    exact hc
  have hfin (c : ℕ) (x : ℕ) : ν.convolutionPower c {x} ≠ ∞ := by
    induction c generalizing x with
    | zero => rw [convolutionPower_zero]; exact measure_ne_top _ _
    | succ c ih =>
      rw [convolutionPower_succ, conv_apply_singleton_nat]
      exact ENNReal.sum_ne_top.2 fun j _ ↦
        ENNReal.mul_ne_top (ih j) measure_singleton_lt_top.ne
  rw [measureReal_def, bind_apply (measurableSet_singleton _)
    (measurable_of_countable _).aemeasurable, lintegral_countable',
    tsum_eq_sum (s := Finset.range (t / b + 1)) fun c hc ↦ by rw [hzero c hc, zero_mul],
    ENNReal.toReal_sum fun c _ ↦ ENNReal.mul_ne_top (hfin c t) measure_singleton_lt_top.ne]
  simp only [ENNReal.toReal_mul, measureReal_def, gwKernel_apply, mul_comm]

/-- If every individual has at least `b` children, then `j` individuals have at least `b ^ n * j`
descendants after `n` generations. -/
theorem ae_pow_mul_le_gwKernel_pow {b : ℕ} (h : ∀ᵐ k ∂ν, b ≤ k) (n j : ℕ) :
    ∀ᵐ t ∂(ν.gwKernel ^ n) j, b ^ n * j ≤ t := by
  induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply, ae_dirac_eq]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one]
    refine Kernel.ae_comp_of_ae_ae .of_discrete ?_
    filter_upwards [ih] with c hc
    filter_upwards [ae_mul_le_gwKernel h c] with t ht
    rw [Nat.add_comm, pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left b hc).trans ht

/-- At a point `w` of `𝕜 = ℝ` or `ℂ`, the generating function of the offspring of `n` individuals
is the `n`th power of the offspring generating function `f w = ∫ k, w ^ k ∂ν`. -/
theorem integral_pow_gwKernel {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (w : 𝕜) :
    ∫ k, w ^ k ∂ν.gwKernel n = (∫ k, w ^ k ∂ν) ^ n := by
  rw [gwKernel_apply, integral_pow_convolutionPower]

/-- The generating function of the offspring of `n` individuals is the `n`th power of the offspring
generating function `f`. -/
theorem pgf_gwKernel (n : ℕ) (t : ℝ) : pgf id (ν.gwKernel n) t = pgf id ν t ^ n := by
  rw [gwKernel_apply, pgf_convolutionPower]

/-- The branching property of the whole process: the sum of independent Galton–Watson chains
with initial laws `ρ` and `σ` is a Galton–Watson chain with initial law `ρ ∗ σ`. The convolution on
the right is taken in the path space `ℕ → ℕ`, so it is the law of the sum of the two paths under
the product of their laws. -/
theorem markovChainLaw_conv_gwKernel [IsProbabilityMeasure ν] (ρ σ : Measure ℕ)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    markovChainLaw (ρ ∗ σ) ν.gwKernel =
      markovChainLaw ρ ν.gwKernel ∗ markovChainLaw σ ν.gwKernel := by
  set P := markovChainLaw ρ ν.gwKernel
  set Q := markovChainLaw σ ν.gwKernel
  -- `P ∗ Q` starts from `ρ ∗ σ` and satisfies the Markov recursion: the joint law of a prefix and
  -- the next state, being additive in the path, is the convolution of those of `P` and `Q`, and
  -- the branching property lets the convolution pass through the last step
  symm
  refine eq_markovChainLaw (ρ ∗ σ) ν.gwKernel ?_ fun n => ?_
  · have h := map_conv_addMonoidHom (μ := P) (ν := Q) (Pi.evalAddMonoidHom (fun _ : ℕ => ℕ) 0)
      (measurable_pi_apply 0)
    have he : ⇑(Pi.evalAddMonoidHom (fun _ : ℕ => ℕ) 0) = fun x => x 0 := by
      ext; simp
    rw [he] at h
    rw [h, markovChainLaw_map_eval_zero, markovChainLaw_map_eval_zero]
  · let pre : (ℕ → ℕ) →+ (Fin (n + 1) → ℕ) :=
      AddMonoidHom.pi fun i : Fin (n + 1) => Pi.evalAddMonoidHom (fun _ : ℕ => ℕ) i.val
    let pair : (ℕ → ℕ) →+ (Fin (n + 1) → ℕ) × ℕ :=
      pre.prod (Pi.evalAddMonoidHom (fun _ : ℕ => ℕ) (n + 1))
    have hpre : Measurable pre := Measurable.of_eval fun i => measurable_pi_apply _
    have hpair : Measurable pair := hpre.prodMk (measurable_pi_apply _)
    have h1 := map_conv_addMonoidHom (μ := P) (ν := Q) pair hpair
    have h2 := map_conv_addMonoidHom (μ := P) (ν := Q) pre hpre
    have hP := markovChainLaw_map_prefix_succ_eq_compProd ρ ν.gwKernel n
    have hQ := markovChainLaw_map_prefix_succ_eq_compProd σ ν.gwKernel n
    have hK : ∀ u v : Fin (n + 1) → ℕ,
        (ν.gwKernel.comap (fun w : Fin (n + 1) → ℕ => w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) (u + v) =
        (ν.gwKernel.comap (fun w : Fin (n + 1) → ℕ => w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) u ∗
        (ν.gwKernel.comap (fun w : Fin (n + 1) → ℕ => w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) v := fun u v => by
      simp only [Kernel.comap_apply, Pi.add_apply, gwKernel_add]
    have := compProd_conv_compProd hK (P.map pre) (Q.map pre)
    have hpre' : ⇑pre = fun x (i : Fin (n + 1)) => x i.val := by
      ext; simp [pre]
    have hpair' : ⇑pair = fun x => ((fun i : Fin (n + 1) => x i.val), x (n + 1)) := by
      ext <;> simp [pair, pre]
    rw [hpre'] at h2 this
    rw [hpair'] at h1
    rw [h1, hP, hQ, this, h2]

/-- The chain started from `j + k` individuals has the law of the sum of independent chains started
from `j` and from `k` individuals. -/
theorem markovChainLaw_dirac_add_gwKernel [IsProbabilityMeasure ν] (j k : ℕ) :
    markovChainLaw (dirac (j + k)) ν.gwKernel =
      markovChainLaw (dirac j) ν.gwKernel ∗ markovChainLaw (dirac k) ν.gwKernel := by
  rw [← markovChainLaw_conv_gwKernel, dirac_conv_dirac]

end MeasureTheory.Measure
