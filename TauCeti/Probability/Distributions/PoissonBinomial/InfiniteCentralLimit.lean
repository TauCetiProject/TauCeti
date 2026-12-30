/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.PoissonBinomial.CentralLimit
import TauCeti.Probability.Distributions.PoissonBinomial.Transforms

/-!
# The central limit theorem for infinite sums of independent Bernoulli variables

Let `p i`, for `i` in any index type, be success probabilities with `∑ᵢ p i < ∞`. The sum of
independent Bernoulli variables with these parameters has the characteristic function
`t ↦ ∏ᵢ (1 - p i + p i exp (i t))`, the mean `∑ᵢ p i` and the variance `∑ᵢ p i (1 - p i)`. For a
finite family its law is the Poisson-binomial law. This file extends the central limit theorem for
Poisson-binomial laws to summable families: along any sequence of such laws whose variance tends to
infinity, the standardized variables converge in distribution to the standard Gaussian law. The laws
are given by their characteristic functions, so no realization as a sum is needed.

## Main results

* `ProbabilityTheory.HasLaw.tendstoInDistribution_of_charFun_eq_tprod`: if the law of `X n` has the
  characteristic function `t ↦ ∏ᵢ (1 - p n i + p n i exp (i t))`, with `p n` summable and
  `∑ᵢ p n i (1 - p n i) → ∞`, then `(X n - ∑ᵢ p n i) / √(∑ᵢ p n i (1 - p n i)) → N(0, 1)` in
  distribution.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Theorem 4.6.1 (p. 72).
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 4.2.25.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology TauCeti TauCeti.Probability

namespace ProbabilityTheory

/-- The characteristic function of a Bernoulli variable has norm at most `1`. -/
private theorem norm_one_sub_add_mul_exp_le_one (a : unitInterval) (t : ℝ) :
    ‖1 - (a : ℂ) + a * cexp (I * t)‖ ≤ 1 := by
  have h : ‖cexp (I * t)‖ ≤ 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
  calc ‖1 - (a : ℂ) + a * cexp (I * t)‖
      ≤ ‖((1 - a : ℝ) : ℂ)‖ + ‖((a : ℝ) : ℂ) * cexp (I * t)‖ := by
        simpa using norm_add_le (1 - (a : ℂ)) (a * cexp (I * t))
    _ ≤ (1 - a) + a * 1 := by
        rw [norm_mul, norm_real, norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 (unitInterval.le_one a)),
          Real.norm_of_nonneg (unitInterval.nonneg a)]
        gcongr
        exact unitInterval.nonneg a
    _ = 1 := by ring

variable {ι : Type*} {p : ι → unitInterval}

/-- The finite products of Bernoulli characteristic functions converge to the infinite product, also
along converging arguments. -/
private theorem tendsto_prod_one_sub_add_mul_exp (hs : Summable fun i ↦ (p i : ℝ))
    {u : Finset ι → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun s ↦ ∏ i ∈ s, (1 - (p i : ℂ) + p i * cexp (I * u s))) atTop
      (𝓝 (∏' i, (1 - (p i : ℂ) + p i * cexp (I * t)))) := by
  have hmul : Multipliable fun i ↦ 1 - (p i : ℂ) + p i * cexp (I * t) :=
    (Complex.multipliable_one_add_of_summable
      ((Complex.summable_ofReal.2 hs).mul_right (cexp (I * t) - 1))).congr fun i ↦ by ring
  -- the finite products at `u s` and at `t` differ by at most `‖exp (i u s) - exp (i t)‖ ∑ᵢ p i`
  have hdiff : Tendsto (fun s ↦ ∏ i ∈ s, (1 - (p i : ℂ) + p i * cexp (I * u s)) -
      ∏ i ∈ s, (1 - (p i : ℂ) + p i * cexp (I * t))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s ↦ (∑' i, (p i : ℝ)) * ‖cexp (I * u s) - cexp (I * t)‖)
      (fun s ↦ ?_) ?_
    · refine (norm_prod_sub_prod_le_sum_norm_sub _
        (fun i _ ↦ norm_one_sub_add_mul_exp_le_one (p i) _)
        fun i _ ↦ norm_one_sub_add_mul_exp_le_one (p i) _).trans ?_
      have hterm (i : ι) : ‖1 - (p i : ℂ) + p i * cexp (I * u s) -
          (1 - (p i : ℂ) + p i * cexp (I * t))‖ = p i * ‖cexp (I * u s) - cexp (I * t)‖ := by
        rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_real,
          Real.norm_of_nonneg (unitInterval.nonneg (p i))]
      simp only [hterm, ← Finset.sum_mul]
      gcongr
      exact hs.sum_le_tsum _ fun i _ ↦ unitInterval.nonneg (p i)
    · have hexp : Tendsto (fun s ↦ cexp (I * u s)) atTop (𝓝 (cexp (I * t))) :=
        ((by fun_prop : Continuous fun x : ℝ ↦ cexp (I * x)).tendsto t).comp hu
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hexp).const_mul (∑' i, (p i : ℝ))
  simpa using hdiff.add hmul.hasProd

/-- The variance of a Bernoulli variable is nonnegative. -/
private theorem mul_one_sub_nonneg (a : unitInterval) : 0 ≤ (a : ℝ) * (1 - a) :=
  mul_nonneg (unitInterval.nonneg a) (sub_nonneg.2 (unitInterval.le_one a))

/-- The variances of the Bernoulli variables of a summable family are summable. -/
private theorem summable_mul_one_sub (hs : Summable fun i ↦ (p i : ℝ)) :
    Summable fun i ↦ (p i : ℝ) * (1 - p i) :=
  hs.of_nonneg_of_le (fun _ ↦ mul_one_sub_nonneg _) fun _ ↦
    mul_le_of_le_one_right (unitInterval.nonneg _) (sub_le_self _ (unitInterval.nonneg _))

/-- Let `μ` have the characteristic function `t ↦ ∏ᵢ (1 - p i + p i exp (i t))`, with `p` summable.
The characteristic functions of the standardized Poisson-binomial laws
of the finite subfamilies of `p` converge to that of the standardized law `μ`. -/
private theorem tendsto_charFun_standardized_poissonBinomialMeasure
    (hs : Summable fun i ↦ (p i : ℝ)) {μ : Measure ℝ}
    (hμ : ∀ t, charFun μ t = ∏' i, (1 - (p i : ℂ) + p i * cexp (I * t))) (t : ℝ) :
    Tendsto (fun s : Finset ι ↦
        charFun (((poissonBinomialMeasure fun i : s ↦ p i).map (Nat.cast : ℕ → ℝ)).map
          fun x ↦ (x - ∑ i ∈ s, (p i : ℝ)) / √(∑ i ∈ s, (p i : ℝ) * (1 - p i))) t) atTop
      (𝓝 (charFun (μ.map
        fun x ↦ (x - ∑' i, (p i : ℝ)) / √(∑' i, (p i : ℝ) * (1 - p i))) t)) := by
  have hprod (s : Finset ι) (u : ℝ) : ∏ i : s, (1 - (p i : ℂ) + p i * cexp (I * u)) =
      ∏ i ∈ s, (1 - (p i : ℂ) + p i * cexp (I * u)) :=
    Finset.prod_coe_sort s fun i ↦ 1 - (p i : ℂ) + p i * cexp (I * u)
  simp only [Measure.charFun_map_sub_div, hμ, charFun_map_cast_poissonBinomialMeasure, hprod]
  have hsv := summable_mul_one_sub hs
  rcases eq_or_ne (∑' i, (p i : ℝ) * (1 - p i)) 0 with hv | hv
  · -- without variance, all standardized variables are `0`, by the convention `x / 0 = 0`
    have h0 (i : ι) : (p i : ℝ) * (1 - p i) = 0 := congrFun
      ((hasSum_zero_iff_of_nonneg fun _ ↦ mul_one_sub_nonneg _).1 (hv ▸ hsv.hasSum)) i
    simp [h0]
  have hσ := (Real.continuous_sqrt.tendsto _).comp hsv.hasSum
  have hσ0 : √(∑' i, (p i : ℝ) * (1 - p i)) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (hv.lt_of_le' (tsum_nonneg fun _ ↦ mul_one_sub_nonneg _))
  refine Tendsto.mul ?_ (tendsto_prod_one_sub_add_mul_exp hs (tendsto_const_nhds.div hσ hσ0))
  have h := (hs.hasSum.div hσ hσ0).mul_const t
  simpa [Function.comp_def] using
    ((by fun_prop : Continuous fun a : ℝ ↦ cexp (-(a : ℂ) * I)).tendsto _).comp h

/-- **The central limit theorem for infinite sums of independent Bernoulli variables.** Let the
real variable `X n`, on its own probability space, have a law with the characteristic function
`t ↦ ∏ᵢ (1 - p n i + p n i exp (i t))` of a sum of independent Bernoulli variables of parameters
`p n i`, `i : ι n`, where `∑ᵢ p n i < ∞`. If the variance `∑ᵢ p n i (1 - p n i)` tends to infinity,
then the standardized variables `(X n - ∑ᵢ p n i) / √(∑ᵢ p n i (1 - p n i))` converge in
distribution to any random variable `Y` with the standard Gaussian law. -/
theorem HasLaw.tendstoInDistribution_of_charFun_eq_tprod {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P')
    {ι : ℕ → Type*} {p : (n : ℕ) → ι n → unitInterval} {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℝ} {μ : ℕ → Measure ℝ}
    (hX : ∀ n, HasLaw (X n) (μ n) (P n)) (hs : ∀ n, Summable fun i ↦ (p n i : ℝ))
    (hμ : ∀ n t, charFun (μ n) t = ∏' i, (1 - (p n i : ℂ) + p n i * cexp (I * t)))
    (hvar : Tendsto (fun n ↦ ∑' i, (p n i : ℝ) * (1 - p n i)) atTop atTop) :
    TendstoInDistribution
      (fun n ω ↦ (X n ω - ∑' i, (p n i : ℝ)) / √(∑' i, (p n i : ℝ) * (1 - p n i)))
      atTop Y P P' := by
  let g (n : ℕ) (x : ℝ) : ℝ := (x - ∑' i, (p n i : ℝ)) / √(∑' i, (p n i : ℝ) * (1 - p n i))
  have hg (n : ℕ) : HasLaw (fun ω ↦ g n (X n ω)) ((μ n).map (g n)) (P n) :=
    (hasLaw_map (by fun_prop)).fun_comp (hX n)
  refine (tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (hg n).aemeasurable)
    hY.aemeasurable).2 fun t ↦ ?_
  simp only [(hg _).map_eq, g]
  -- replace each family by a finite subfamily, such that the characteristic function at `t` and
  -- the variance change little
  choose s hs' using fun n ↦
    ((Metric.tendsto_nhds.1 (tendsto_charFun_standardized_poissonBinomialMeasure (hs n) (hμ n) t)
      _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))).and
      ((summable_mul_one_sub (hs n)).hasSum.eventually_const_lt (sub_one_lt _))).exists
  have hfin := hY.tendstoInDistribution_poissonBinomialMeasure
    (p := fun n (i : s n) ↦ p n i) (X := fun _ ↦ id) (fun n ↦ HasLaw.id)
    (tendsto_atTop_mono (fun n ↦ (hs' n).2.le.trans_eq
      (Finset.sum_coe_sort _ fun i ↦ (p n i : ℝ) * (1 - p n i)).symm)
      (tendsto_atTop_add_const_right _ (-1) hvar))
  refine (hfin.tendsto_charFun t).congr_dist (squeeze_zero (fun n ↦ dist_nonneg)
    (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
  convert (hs' n).1.le using 3
  rw [Measure.map_map (by fun_prop) measurable_from_nat]
  simp only [Function.comp_def, id_eq, Finset.sum_coe_sort _ fun i ↦ (p n i : ℝ),
    Finset.sum_coe_sort _ fun i ↦ (p n i : ℝ) * (1 - p n i)]

end ProbabilityTheory
