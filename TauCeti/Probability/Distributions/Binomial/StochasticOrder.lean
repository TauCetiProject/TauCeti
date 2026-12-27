/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.StochasticOrder.Basic
public import TauCeti.Probability.StochasticOrder.LikelihoodRatio
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Data.Nat.Choose.Ratio
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.Distributions.Poisson.ConvolutionPower
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.StochasticOrder.Convolution

/-!
# Stochastic comparison of binomial laws

Increasing either the number of trials or the success probability increases a binomial law
in first-order stochastic order. We express this through the usual stochastic order
`TauCeti.StochasticLE` of the laws on `ℕ`, reversed cdf inequalities for the real cast laws,
inequalities between their interior quantiles, and almost-sure order under their
common-uniform quantile coupling. Zero trials and success probabilities zero and one
are included.

The success-probability comparison uses the same independent uniform trials at both
thresholds. The trial-count comparison adds independent Bernoulli trials, using the native
binomial convolution identity. Both are stated in the usual stochastic order
(`TauCeti.Probability.stochasticLE_binomial`), from which the cdf comparisons follow. The
resulting joint comparison allows both parameters to vary.

`TauCeti.likelihoodRatioLE_map_cast_binomial` gives the stronger likelihood ratio comparison
when both parameters increase.

A binomial law is also compared with a Poisson law: `Bin(n, p)` is below the Poisson law of mean
`n r` as soon as `e^(-r) ≤ 1 - p`
(`TauCeti.Probability.stochasticLE_binomial_poissonMeasure`), by comparing each trial with an
independent Poisson variable of mean `r`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Chapter 1.
* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal unitInterval

namespace TauCeti.Probability

/-- Increasing the success probability increases a binomial law in the usual stochastic order.
This includes success probabilities zero and one. -/
theorem stochasticLE_binomial_of_le_prob (n : ℕ) {p q : I} (hpq : p ≤ q) :
    StochasticLE Bin(n, p) Bin(n, q) := by
  classical
  let P := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hmass (r : I) : (uniformMeasure 0 1).real (Iic (r : ℝ)) = r := by
    rw [← cdf_eq_real, cdf_uniformMeasure zero_lt_one]
    split_ifs with hzero hone
    · exact (le_antisymm hzero r.property.1).symm
    · exact (le_antisymm r.property.2 hone).symm
    · simp
  have hlaw (r : I) :
      HasLaw (fun z : Fin n → ℝ ↦ (Finset.univ.filter fun i ↦ z i ≤ r).card)
        Bin(n, r) P := by
    simpa only [P, poissonBinomialMeasure_const, Fintype.card_fin, hmass,
      Subtype.coe_eta, mem_Iic] using
      (hasLaw_card_filter_mem_pi (fun _ : Fin n ↦ uniformMeasure 0 1)
        (s := fun _ ↦ Iic (r : ℝ)) (fun _ ↦ measurableSet_Iic.nullMeasurableSet))
  rw [← (hlaw p).map_eq, ← (hlaw q).map_eq]
  exact stochasticLE_map_of_ae_le (hlaw p).aemeasurable (hlaw q).aemeasurable <|
    ae_of_all _ fun z ↦ Finset.card_le_card <|
      Finset.monotone_filter_right _ fun _ _ hi ↦ hi.trans hpq

/-- Increasing the success probability decreases the cdf of a real-cast binomial law.
This includes success probabilities zero and one. -/
theorem cdf_map_cast_binomial_le_of_le_prob (n : ℕ) {p q : I} (hpq : p ≤ q) (x : ℝ) :
    cdf Bin(ℝ, n, q) x ≤ cdf Bin(ℝ, n, p) x :=
  (stochasticLE_iff_cdf_le _ _).1
    ((stochasticLE_binomial_of_le_prob n hpq).map (by fun_prop) Nat.mono_cast) x

/-- Adding trials increases a binomial law in the usual stochastic order while keeping the
success probability fixed. -/
theorem stochasticLE_binomial_of_le_trials {n m : ℕ} (hnm : n ≤ m) (p : I) :
    StochasticLE Bin(n, p) Bin(m, p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  -- Under the product of `Bin(n, p)` and `Bin(k, p)`, the first coordinate, of law `Bin(n, p)`,
  -- lies below the sum, of law `Bin(n + k, p)`.
  let P := (binomial n p).prod (binomial k p)
  have hfst : HasLaw Prod.fst Bin(n, p) P := measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd Bin(k, p) P := measurePreserving_snd.hasLaw
  have hindep : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).2 HasLaw.id
  have hsum : HasLaw (fun z : ℕ × ℕ ↦ z.1 + z.2) Bin(n + k, p) P := by
    simpa only [binomial_conv_binomial] using hindep.hasLaw_fun_add hfst hsnd
  rw [← hfst.map_eq, ← hsum.map_eq]
  exact stochasticLE_map_of_ae_le .of_discrete .of_discrete
    (ae_of_all _ fun z ↦ Nat.le_add_right z.1 z.2)

/-- Adding trials decreases the cdf of a real-cast binomial law while keeping the success
probability fixed. -/
theorem cdf_map_cast_binomial_le_of_le_trials {n m : ℕ} (hnm : n ≤ m) (p : I) (x : ℝ) :
    cdf Bin(ℝ, m, p) x ≤ cdf Bin(ℝ, n, p) x :=
  (stochasticLE_iff_cdf_le _ _).1
    ((stochasticLE_binomial_of_le_trials hnm p).map (by fun_prop) Nat.mono_cast) x

/-- Increasing both binomial parameters increases a binomial law in the usual stochastic order,
including the zero-trial and deterministic-probability boundaries. -/
theorem stochasticLE_binomial {n m : ℕ} {p q : I} (hnm : n ≤ m) (hpq : p ≤ q) :
    StochasticLE Bin(n, p) Bin(m, q) :=
  (stochasticLE_binomial_of_le_trials hnm p).trans (stochasticLE_binomial_of_le_prob m hpq)

/-- **Domination of a binomial law by a Poisson law.** If `e^(-r) ≤ 1 - p`, that is, if a Poisson
variable of mean `r` is positive with probability at least `p`, then `Bin(n, p)` is below the
Poisson law of mean `n r` in the usual stochastic order. -/
theorem stochasticLE_binomial_poissonMeasure (n : ℕ) {p : I} {r : ℝ≥0}
    (h : Real.exp (-r) ≤ 1 - p) : StochasticLE Bin(n, p) (poissonMeasure (n * r)) := by
  -- It is enough to treat one trial.
  suffices h1 : StochasticLE (bernoulliMeasure (1 : ℕ) 0 p) (poissonMeasure r) by
    simpa only [bernoulliMeasure_convolutionPower, poissonMeasure_convolutionPower] using
      h1.convolutionPower n
  refine (stochasticLE_def _ _).2 fun s hs hu ↦ ?_
  by_cases h0 : 0 ∈ s
  · obtain rfl : s = univ := eq_univ_of_forall fun k ↦ hu (Nat.zero_le k) h0
    simp
  by_cases h1 : 1 ∈ s
  · -- The set `s` consists of the positive integers.
    obtain rfl : s = {0}ᶜ := by
      ext k
      simp only [mem_compl_iff, mem_singleton_iff]
      exact ⟨fun hk hk0 ↦ h0 (hk0 ▸ hk), fun hk ↦ hu (Nat.one_le_iff_ne_zero.2 hk) h1⟩
    rw [bernoulliMeasure_apply_of_mem_of_notMem p hs h1 h0, prob_compl_eq_one_sub (by simp),
      ← ofReal_measureReal, poissonMeasure_real_singleton_zero, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Real.exp_pos _).le, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa using by linarith)
  · rw [bernoulliMeasure_apply_of_notMem_of_notMem p hs h1 h0]
    exact zero_le

/-- Increasing both binomial parameters decreases the cdf, including the zero-trial and
deterministic-probability boundaries. -/
theorem cdf_map_cast_binomial_le {n m : ℕ} {p q : I} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : cdf Bin(ℝ, m, q) x ≤ cdf Bin(ℝ, n, p) x :=
  (cdf_map_cast_binomial_le_of_le_prob m hpq x).trans
    (cdf_map_cast_binomial_le_of_le_trials hnm p x)

/-- Every interior binomial quantile increases with the number of trials and the success
probability, including deterministic laws. -/
theorem quantile_map_cast_binomial_le {n m : ℕ} {p q : I} (hnm : n ≤ m) (hpq : p ≤ q)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Bin(ℝ, n, p).quantile u ≤ Bin(ℝ, m, q).quantile u :=
  (Measure.cdf_le_iff_quantile_le _ _).1 (cdf_map_cast_binomial_le hnm hpq) u hu0 hu1

/-- The common-uniform quantile coupling of binomial laws is almost surely ordered when
both parameters increase. Its marginals are given by `Measure.isCoupling_quantileCoupling`. -/
theorem ae_fst_le_snd_quantileCoupling_map_cast_binomial {n m : ℕ} {p q : I} (hnm : n ≤ m)
    (hpq : p ≤ q) :
    ∀ᵐ z ∂Bin(ℝ, n, p).quantileCoupling Bin(ℝ, m, q), z.1 ≤ z.2 :=
  Measure.ae_fst_le_snd_quantileCoupling _ _ (cdf_map_cast_binomial_le hnm hpq)

end TauCeti.Probability

namespace TauCeti

open unitInterval

/-- **Binomial laws increase in the likelihood ratio order** with the number of trials and the
success probability: `Bin(n, p) ≤lr Bin(m, q)` for `n ≤ m` and `p ≤ q`, boundaries included. -/
theorem likelihoodRatioLE_map_cast_binomial {n m : ℕ} {p q : I} (hnm : n ≤ m) (hpq : p ≤ q) :
    LikelihoodRatioLE ((binomial n p).map (Nat.cast : ℕ → ℝ))
      ((binomial m q).map (Nat.cast : ℕ → ℝ)) := by
  refine likelihoodRatioLE_map_natCast_of_forall fun k j hkj ↦ ?_
  simp only [binomial_singleton]
  rw [← ENNReal.ofReal_mul binomial_nonneg, ← ENNReal.ofReal_mul binomial_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases lt_or_ge n j with hnj | hjn
  · rw [Nat.choose_eq_zero_of_lt hnj, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
    exact mul_nonneg binomial_nonneg binomial_nonneg
  -- With `j = k + d`, the comparison is `(p (1 - q)) ^ d ≤ ((1 - p) q) ^ d` together with the
  -- monotonicity of `C(m, j) / C(n, j)` in `j`.
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have hc : (n.choose (k + d) * m.choose k : ℝ) ≤ n.choose k * m.choose (k + d) := by
    exact_mod_cast Nat.choose_mul_choose_le_choose_mul_choose hnm hkj
  have hpq' : (p : ℝ) ^ d * (1 - q) ^ d ≤ (1 - p) ^ d * q ^ d := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (nonneg p) (one_sub_nonneg q))
      (by nlinarith [Subtype.coe_le_coe.2 hpq]) d
  have hn : n - k = n - (k + d) + d := by omega
  have hm : m - k = m - (k + d) + d := by omega
  rw [hn, hm]
  calc (n.choose (k + d) : ℝ) * p ^ (k + d) * (1 - p) ^ (n - (k + d)) *
        (m.choose k * q ^ k * (1 - q) ^ (m - (k + d) + d))
      = (n.choose (k + d) * m.choose k) * (p ^ k * (1 - p) ^ (n - (k + d)) * q ^ k *
          (1 - q) ^ (m - (k + d))) * (p ^ d * (1 - q) ^ d) := by ring
    _ ≤ (n.choose k * m.choose (k + d)) * (p ^ k * (1 - p) ^ (n - (k + d)) * q ^ k *
          (1 - q) ^ (m - (k + d))) * ((1 - p) ^ d * q ^ d) := by
        have := nonneg p
        have := one_sub_nonneg p
        have := nonneg q
        have := one_sub_nonneg q
        gcongr
    _ = n.choose k * p ^ k * (1 - p) ^ (n - (k + d) + d) *
          (m.choose (k + d) * q ^ (k + d) * (1 - q) ^ (m - (k + d))) := by ring

end TauCeti
