/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Moments and moment-generating functions of sums under a product measure

The multinomial expansion and finite-product integration express every natural moment of a sum
of coordinate statistics in terms of their individual moments. The finite index set
`Finset.piAntidiag Finset.univ n` consists exactly of the exponent vectors with total degree `n`.

A statistic of the form `x ↦ ∑ j, f j (x j)` under a finite product measure `Measure.pi μ` has
exponential `∏ j, exp (t * f j (x j))`, so Fubini's theorem turns its moment-generating function
into the product of the coordinate ones. For a product of *nonzero* measures each factor is
positive exactly on its exponential-integrability domain, so the domain of the sum is then the
intersection of the domains of the coordinates. That step genuinely needs the coordinates to be
nonzero: under the zero measure, for instance, the moment-generating function vanishes everywhere
while the integrability domain is all of `ℝ`.

These are the facts that turn a quadratic statistic of a Gaussian vector, written in
eigen-coordinates, into a product of one-dimensional moment-generating functions.

The variance of a sum of coordinates is simpler still: the coordinates are independent, so their
variances add (`ProbabilityTheory.variance_sum_pi`), and Chebyshev's inequality bounds the
probability that the sum deviates from its mean by at least `t` by the sum of the variances over
`t²`. For the average of `n` independent copies of
one square integrable statistic this gives variance `Var[f] / n`, and Chebyshev's inequality turns
that into the **weak law of large numbers** with an explicit rate: the average deviates from the
mean by at least `t` with probability at most `Var[f] / (n t²)`.

## Main results

* `TauCeti.integral_pow_sum_pi` — the multinomial formula for natural moments of coordinate sums;
* `TauCeti.mgf_sum_pi` — the moment-generating function of a sum of coordinate
  statistics factors over the coordinates, for every argument;
* `TauCeti.integrableExpSet_sum_pi` — for a product of nonzero σ-finite measures, its
  exponential-integrability domain is the intersection of the coordinate domains;
* `TauCeti.meas_ge_le_sum_variance_div_sq_pi` — Chebyshev's inequality for a sum of
  square-integrable coordinate statistics, with the sum of their variances;
* `TauCeti.meas_ge_le_variance_div_card_mul_sq_pi` — the weak law of large numbers in Chebyshev's
  form, for the average of independent copies of a square-integrable statistic;
* `TauCeti.measureReal_pi_deviation_le` — its specialization to a statistic with values in
  `[a, b]`, whose variance is at most `((b - a) / 2) ^ 2`.
* `TauCeti.measure_pi_le_abs_sum_sub_integral_le` — Chebyshev's inequality for the sum of the
  centred variables `g (u i) - ∫ g dν`, with the variance bounded by `‖g‖²` in `L²(ν)`.
* `TauCeti.measure_pi_le_norm_sum_le_eLpNorm_one` — Markov's inequality for the sum of the variables
  `f (u i)`, in terms of the norm of `f` in `L¹(ν)`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
  {μ : ∀ i, Measure (E i)}

/-- The natural moment of a sum of coordinate statistics under a finite product measure is the
multinomial sum of products of their moments. Integrability of the coordinate powers through
order `n` suffices; the measures need not be probability measures. -/
theorem integral_pow_sum_pi [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
    (f : ∀ i, E i → 𝕜) (n : ℕ)
    (hf : ∀ i m, m ≤ n → Integrable (fun x ↦ f i x ^ m) (μ i)) :
    ∫ x, (∑ i, f i (x i)) ^ n ∂Measure.pi μ =
      ∑ k ∈ Finset.piAntidiag Finset.univ n,
        (Nat.multinomial Finset.univ k : 𝕜) * ∏ i, ∫ x, f i x ^ k i ∂μ i := by
  -- The zeroth powers ensure finiteness of the component measures, so Fubini applies.
  have (i : ι) : IsFiniteMeasure (μ i) :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : 𝕜) ≠ 0)).mp
      (by simpa using hf i 0 (Nat.zero_le n))
  have hterm (k : ι → ℕ) (hk : k ∈ Finset.piAntidiag Finset.univ n) :
      Integrable (fun x ↦ (Nat.multinomial Finset.univ k : 𝕜) * ∏ i, f i (x i) ^ k i)
        (Measure.pi μ) := by
    apply Integrable.const_mul
    apply Integrable.fintype_prod_dep (f := fun i x ↦ f i x ^ k i)
    intro i
    apply hf i (k i)
    rw [← (Finset.mem_piAntidiag.mp hk).1]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)
  simp_rw [Finset.sum_pow_eq_sum_piAntidiag]
  rw [integral_finsetSum _ hterm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i x ↦ f i x ^ k i)]

/-- Under a product measure the exponential of a sum of coordinate statistics factors over the
coordinates, so Fubini's theorem turns its integral into a product of one-dimensional
moment-generating functions. No integrability hypothesis is needed: off the common domain both
sides are zero. -/
theorem mgf_sum_pi [∀ i, SigmaFinite (μ i)] (f : ∀ i, E i → ℝ) (t : ℝ) :
    mgf (fun x ↦ ∑ j, f j (x j)) (Measure.pi μ) t = ∏ j, mgf (f j) (μ j) t := by
  simp only [mgf, Finset.mul_sum, Real.exp_sum]
  exact integral_fintype_prod_eq_prod fun j (u : E j) ↦ Real.exp (t * f j u)

/-- Under a product of nonzero σ-finite measures, a sum of coordinate statistics has finite
exponential moments of order `t` exactly when every coordinate does. -/
theorem integrableExpSet_sum_pi [∀ i, SigmaFinite (μ i)] [∀ i, NeZero (μ i)]
    (f : ∀ i, E i → ℝ) :
    integrableExpSet (fun x ↦ ∑ j, f j (x j)) (Measure.pi μ) =
      ⋂ j, integrableExpSet (f j) (μ j) := by
  -- Each moment-generating function, including that of the product measure (nonzero by
  -- `Measure.instNeZeroPi`), is positive exactly on its integrability domain.
  ext t
  simp only [Set.mem_iInter, integrableExpSet, Set.mem_ofPred_eq, ← mgf_pos_iff, mgf_sum_pi]
  refine ⟨fun h j ↦ mgf_nonneg.lt_of_ne' fun hj ↦ ?_, fun h ↦ Finset.prod_pos fun j _ ↦ h j⟩
  exact absurd (Finset.prod_eq_zero (Finset.mem_univ j) hj) h.ne'

section WeakLaw

/-- **Chebyshev's inequality for a sum of independent coordinates.** Under a finite product of
probability measures, a sum `∑ j, f j (x j)` of square-integrable coordinate statistics deviates
from its mean `∑ j, ∫ f j dμ j` by at least `t` with probability at most `(∑ j, Var[f j]) / t²`. -/
theorem meas_ge_le_sum_variance_div_sq_pi [∀ i, IsProbabilityMeasure (μ i)] {f : ∀ i, E i → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (μ i)) {t : ℝ} (ht : 0 < t) :
    Measure.pi μ {x | t ≤ |∑ j, f j (x j) - ∑ j, ∫ a, f j a ∂μ j|} ≤
      ENNReal.ofReal ((∑ j, Var[f j; μ j]) / t ^ 2) := by
  -- The coordinates are independent, so the variance of the sum is the sum of the variances
  -- (`variance_sum_pi`), and this is Chebyshev's inequality `meas_ge_le_variance_div_sq`.
  have hsum : (fun x : ∀ i, E i ↦ ∑ j, f j (x j)) = ∑ j, fun x : ∀ i, E i ↦ f j (x j) := by
    ext x
    simp only [Finset.sum_apply]
  have hmemLp : MemLp (fun x : ∀ i, E i ↦ ∑ j, f j (x j)) 2 (Measure.pi μ) := by
    rw [hsum]
    exact memLp_finsetSum' _ fun j _ ↦ (hf j).comp_measurePreserving (measurePreserving_eval μ j)
  have hmean : ∫ x, ∑ j, f j (x j) ∂Measure.pi μ = ∑ j, ∫ a, f j a ∂μ j := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_comp_eval ((hf j).integrable one_le_two)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_comp_eval (hf j).aestronglyMeasurable
  have h := meas_ge_le_variance_div_sq hmemLp ht
  rwa [hmean, hsum, variance_sum_pi hf] at h

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- **The weak law of large numbers, in Chebyshev's form.** Under the product of `|ι|` copies of a
probability measure `ν`, the average of a square-integrable statistic `f` over the coordinates
deviates from its mean `∫ f dν` by at least `t` with probability at most `Var[f] / (|ι| t²)`. -/
theorem meas_ge_le_variance_div_card_mul_sq_pi [Nonempty ι] {f : Ω → ℝ} (hf : MemLp f 2 ν)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : ι => ν) {x | t ≤ |(∑ j, f (x j)) / Fintype.card ι - ∫ a, f a ∂ν|} ≤
      ENNReal.ofReal (Var[f; ν] / (Fintype.card ι * t ^ 2)) := by
  -- The average is the sum of the coordinates `f (x j) / |ι|`, whose variances `Var[f] / |ι|²`
  -- add up to `Var[f] / |ι|` (`meas_ge_le_sum_variance_div_sq_pi`).
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := meas_ge_le_sum_variance_div_sq_pi (μ := fun _ : ι ↦ ν)
    (f := fun _ a ↦ f a * (Fintype.card ι : ℝ)⁻¹) (fun _ ↦ hf.mul_const _) ht
  simp only [integral_mul_const, variance_mul_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_mul] at h
  have hvar : (Fintype.card ι : ℝ) * (Var[f; ν] * (Fintype.card ι : ℝ)⁻¹ ^ 2) / t ^ 2 =
      Var[f; ν] / (Fintype.card ι * t ^ 2) := by
    field_simp
  have hmean : (Fintype.card ι : ℝ) * ((∫ a, f a ∂ν) * (Fintype.card ι : ℝ)⁻¹) = ∫ a, f a ∂ν := by
    field_simp
  simp_rw [hmean, hvar, ← div_eq_mul_inv] at h
  exact h

/-- **Weak law of large numbers for a bounded statistic.** For an almost everywhere measurable
`f : Ω → ℝ` with values almost everywhere in `[a, b]`, the average of `f` over the `|ι|`
coordinates of the product measure deviates from its mean by at least `δ` with probability at most
`((b - a) / 2)² / (|ι| δ²)`: by Popoviciu's inequality the variance of `f` is at most
`((b - a) / 2)²`. -/
theorem measureReal_pi_deviation_le [Nonempty ι] {f : Ω → ℝ} (hfm : AEMeasurable f ν)
    {a b : ℝ} (hf : ∀ᵐ x ∂ν, f x ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : ι => ν).real
        {x | δ ≤ |(∑ j, f (x j)) / Fintype.card ι - ∫ ω, f ω ∂ν|} ≤
      ((b - a) / 2) ^ 2 / (Fintype.card ι * δ ^ 2) := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (meas_ge_le_variance_div_card_mul_sq_pi
    (memLp_of_bounded hf hfm.aestronglyMeasurable 2) hδ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  exact variance_le_sq_of_bounded hf hfm

/-- **Chebyshev's inequality for an i.i.d. sum**, under the product law, with the variance bounded
by the square of the norm of `L²(ν)`. The norm is infinite if `g` is not square integrable, and then
the bound is trivial. -/
theorem measure_pi_le_abs_sum_sub_integral_le (g : Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : ι ↦ ν) {u | ε ≤ |∑ i, (g (u i) - ∫ y, g y ∂ν)|} ≤
      Fintype.card ι * eLpNorm g 2 ν ^ 2 / ENNReal.ofReal ε ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hε.not_ge]
  by_cases hg : MemLp g 2 ν
  swap
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt_top_iff] at hg
    simp [hg, ENNReal.top_div]
  have hvar : ENNReal.ofReal Var[g; ν] ≤ eLpNorm g 2 ν ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal
      (variance_le_expectation_sq hg.aestronglyMeasurable)).trans_eq ?_
    rw [eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable,
      (hg.integrable_norm_pow two_ne_zero).lintegral_enorm_pow_eq_ofReal_integral]
    simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs]
  have h := meas_ge_le_sum_variance_div_sq_pi (μ := fun _ : ι ↦ ν) (fun _ ↦ hg) hε
  rw [Finset.sum_const (Var[g; ν]), Finset.card_univ, nsmul_eq_mul,
    ENNReal.ofReal_div_of_pos (pow_pos hε 2), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hε.le] at h
  simp only [← Finset.sum_sub_distrib] at h
  exact h.trans (by gcongr)

/-- **Markov's inequality for a sum of coordinates.** Under the product of copies of a probability
measure `ν`, the sum `∑ i, f (u i)` over `m` coordinates is at least `ε` in norm with
probability at most `m ‖f‖_{L¹(ν)} / ε`. The norm is infinite if `f` is not almost everywhere
strongly measurable, and then the bound is trivial. -/
theorem measure_pi_le_norm_sum_le_eLpNorm_one {F : Type*} [NormedAddCommGroup F]
    (f : Ω → F) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : ι ↦ ν) {u | ε ≤ ‖∑ i, f (u i)‖} ≤
      Fintype.card ι * eLpNorm f 1 ν / ENNReal.ofReal ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hε.not_ge]
  by_cases hf : AEStronglyMeasurable f ν
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_div]
  have hmp (i : ι) := measurePreserving_eval (fun _ : ι ↦ ν) i
  have hnorm (i : ι) : eLpNorm (fun u : ι → Ω ↦ f (u i)) 1 (Measure.pi fun _ ↦ ν) =
      eLpNorm f 1 ν := eLpNorm_comp_measurePreserving hf (hmp i)
  have hsum : eLpNorm (fun u : ι → Ω ↦ ∑ i, f (u i)) 1 (Measure.pi fun _ ↦ ν) ≤
      Fintype.card ι * eLpNorm f 1 ν := by
    have h := eLpNorm_sum_le (p := 1) (μ := Measure.pi fun _ : ι ↦ ν) (s := Finset.univ)
      (f := fun i (u : ι → Ω) ↦ f (u i)) le_rfl
    simp only [hnorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact (eLpNorm_congr_ae (.of_forall fun u ↦ by simp)).trans_le h
  rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hε).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm]
  refine le_trans ?_ hsum
  have h := mul_meas_ge_le_pow_eLpNorm' (Measure.pi fun _ : ι ↦ ν) one_ne_zero ENNReal.one_ne_top
    (f := fun u : ι → Ω ↦ ∑ i, f (u i)) (ENNReal.ofReal ε)
  simpa only [ENNReal.toReal_one, ENNReal.rpow_one, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using h

end WeakLaw

end TauCeti
