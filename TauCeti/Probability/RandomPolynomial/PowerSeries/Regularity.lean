/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Series
import TauCeti.Probability.RandomField.Excursion.Bulinskaya

/-!
# Almost sure simplicity of the zeros of a Gaussian random power series

Let `F(t) = ∑ k, a k t ^ k` with independent centred Gaussian coefficients `a k` of variances `c k`,
where `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. This file proves that if `c 0 ≠ 0`, then almost
surely all zeros of `F` in `{t | |t| < R}` are simple, so that counting them as a set is almost
surely counting them with multiplicity. If `c 0 = 0` but some `c k ≠ 0`, then `t = 0` is almost
surely a zero, possibly a multiple one, and the other zeros are almost surely simple. More
generally, for a given level `u`, almost surely `F'(t) ≠ 0` at every solution of `F(t) = u` with
`|t| < R` at which `F(t)` has positive variance, that is, at which `c k t ^ k ≠ 0` for some `k`.

The variance of `F(t)` is `∑ k, c k t ^ (2 k)`, and almost every path is analytic, so this is
Bulinskaya's lemma for Gaussian variables, `TauCeti.ae_forall_deriv_ne_zero_of_hasGaussianLaw`.

## Main results

* `TauCeti.Probability.ae_deriv_randomPowerSeries_ne_zero`: the general statement.
* `TauCeti.Probability.ae_deriv_randomPowerSeries_ne_zero_of_variance_one`: standard normal
  coefficients, on `(-1, 1)`.
* `TauCeti.Probability.ae_deriv_randomPowerSeries_ne_zero_of_variance_inv_factorial`: variances
  `1 / k!`, on `ℝ`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §3.2, for these random series.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Lemma 11.2.10, for
  Bulinskaya's lemma.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ℕ → Ω → ℝ}

/-- **The zeros of a Gaussian random power series are almost surely simple.** Let `a k` be
independent with laws `N(0, c k)`, let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every
`r < R`, and let `F(x) = ∑' k, a k x ^ k`. For every level `u`, almost surely `F'(t) ≠ 0` at every
`t` with `|t| < R` and `F(t) = u` for which some `c k t ^ k` is nonzero. This last condition holds
for all `t` if `c 0 ≠ 0`, and for all `t ≠ 0` as soon as some `c k ≠ 0`. -/
theorem ae_deriv_randomPowerSeries_ne_zero {c : ℕ → ℝ≥0} {R : ℝ≥0∞}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) (u : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R → (∃ k, c k ≠ 0 ∧ t ^ k ≠ 0) →
      ∑' k, a k ω * t ^ k = u → deriv (fun x ↦ ∑' k, a k ω * x ^ k) t ≠ 0 := by
  have hG (k : ℕ) : HasGaussianLaw (a k) P := (ha k).hasGaussianLaw
  have hc' (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) :
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k) :=
    (summable_integral_sq_mul_iff_of_hasLaw_gaussianReal ha _).2 (hc r hr)
  have hsum := ae_summable_mul_pow (fun k ↦ (hG k).memLp_two) hc'
  have hU : IsOpen {t : ℝ | ENNReal.ofReal |t| < R ∧ ∃ k, c k ≠ 0 ∧ t ^ k ≠ 0} := by
    refine (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_abs) continuous_const).and ?_
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun k ↦ isOpen_const.and (isOpen_ne_fun (continuous_pow k) continuous_const)
  have h := ae_forall_deriv_ne_zero_of_hasGaussianLaw (P := P)
    (f := fun t ω ↦ ∑' k, a k ω * t ^ k) hU ?_ ?_ ?_ u
  · exact h.mono fun ω hω t ht hk ↦ hω t ⟨ht, hk⟩
  · exact fun t ht ↦ ((hind.isGaussianProcess_of_hasGaussianLaw hG).tsum_mul
      (b := fun _ : Unit ↦ (t ^ ·)) fun _ ↦ hsum.mono fun ω hω ↦ hω t ht.1).hasGaussianLaw_eval ()
  · rintro t ⟨ht, k, hk, htk⟩
    have hvar := hasSum_variance_tsum_mul hG hind (hsum.mono fun ω hω ↦ hω t ht)
    simp only [(ha _).variance_gaussianReal] at hvar
    refine (lt_of_lt_of_le ?_ (le_hasSum hvar k fun _ _ ↦ by positivity)).ne'
    have : 0 < (c k : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    positivity
  · exact (ae_analyticOnNhd_tsum_mul_pow (fun k ↦ (hG k).memLp_two) hc').mono
      fun ω hω t ht ↦ (hω t ht.1).differentiableAt

/-- **The zeros of the random power series with standard normal coefficients are almost surely
simple.** Let `a k` be independent standard normal variables and `F(x) = ∑' k, a k x ^ k`. For
every level `u`, almost surely `F'(t) ≠ 0` at every `t` with `|t| < 1` and `F(t) = u`. -/
theorem ae_deriv_randomPowerSeries_ne_zero_of_variance_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) (u : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, |t| < 1 → ∑' k, a k ω * t ^ k = u →
      deriv (fun x ↦ ∑' k, a k ω * x ^ k) t ≠ 0 := by
  have hc (r : ℝ≥0) (hr : (r : ℝ≥0∞) < 1) :
      Summable fun k ↦ ((1 : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) := by
    have hr' : (r : ℝ) ^ 2 < 1 := pow_lt_one₀ r.coe_nonneg (by exact_mod_cast hr) two_ne_zero
    simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg (r : ℝ)) hr'
  filter_upwards [ae_deriv_randomPowerSeries_ne_zero ha hind hc u] with ω hω t ht
  exact hω t (ENNReal.ofReal_lt_one.2 ht) ⟨0, by simp⟩

open scoped Nat in
/-- **The zeros of the random entire series with variances `1 / k!` are almost surely simple.** Let
`a k` be independent centred normal variables of variances `1 / k!` and `F(x) = ∑' k, a k x ^ k`.
For every level `u`, almost surely `F'(t) ≠ 0` at every real `t` with `F(t) = u`. -/
theorem ae_deriv_randomPowerSeries_ne_zero_of_variance_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) (u : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ∑' k, a k ω * t ^ k = u →
      deriv (fun x ↦ ∑' k, a k ω * x ^ k) t ≠ 0 := by
  have hc (r : ℝ≥0) (_ : (r : ℝ≥0∞) < ⊤) :
      Summable fun k ↦ (((k ! : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) := by
    simpa [pow_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial ((r : ℝ) ^ 2)
  filter_upwards [ae_deriv_randomPowerSeries_ne_zero ha hind hc u] with ω hω t
  exact hω t ENNReal.ofReal_lt_top ⟨0, by simp⟩

end TauCeti.Probability
