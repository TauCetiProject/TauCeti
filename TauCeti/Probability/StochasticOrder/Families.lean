/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.Data.Nat.Choose.Ratio
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.StochasticOrder.LikelihoodRatio

/-!
# Parameter families in the likelihood ratio order

The classical families of laws increase in the likelihood ratio order `TauCeti.LikelihoodRatioLE`
with their location and shape parameters. For laws with densities this is the monotonicity of the
density ratio, in the cross-multiplied form `f y g x ≤ f x g y` for `x ≤ y`
(`TauCeti.likelihoodRatioLE_withDensity_of_forall`); the discrete laws on `ℕ` are pushed to `ℝ`
along the cast, where the same comparison of point masses suffices.

## Main results

* `TauCeti.likelihoodRatioLE_map_natCast_of_forall`: finite measures on `ℕ` whose point masses
  satisfy `μ {n} ν {k} ≤ μ {k} ν {n}` for `k ≤ n` are in the likelihood ratio order on `ℝ`.
* `TauCeti.likelihoodRatioLE_dirac_dirac`: `δ_a ≤lr δ_b` for `a ≤ b`.
* `TauCeti.likelihoodRatioLE_map_cast_poissonMeasure`: Poisson laws increase with the rate,
  including the rate `0`.
* `TauCeti.likelihoodRatioLE_map_cast_binomial`: binomial laws increase with the number of trials
  and the success probability, boundaries included.
* `TauCeti.likelihoodRatioLE_gammaMeasure`: Gamma laws increase with the shape and decrease with
  the rate.
* `TauCeti.likelihoodRatioLE_gaussianReal`: Gaussian laws of a common variance increase with the
  mean, including variance `0`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer Series in Statistics,
  Springer, 2007: §1.C, (1.C.1), p. 42.
-/

public section

open MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Laws on `ℕ` -/

/-- **The likelihood ratio order for laws on `ℕ`.** Finite measures `μ` and `ν` on `ℕ` whose point
masses satisfy `μ {n} ν {k} ≤ μ {k} ν {n}` for `k ≤ n` (the ratio `ν {n} / μ {n}` is
nondecreasing) give laws on `ℝ`, through the cast, in the likelihood ratio order. -/
theorem likelihoodRatioLE_map_natCast_of_forall {μ ν : Measure ℕ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ k n : ℕ, k ≤ n → μ {n} * ν {k} ≤ μ {k} * ν {n}) :
    LikelihoodRatioLE (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) := by
  refine likelihoodRatioLE_iff_measure_mul_le.2 fun s t hs ht hst ↦ ?_
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  rw [Measure.map_apply hm ht, Measure.map_apply hm hs, Measure.map_apply hm hs,
    Measure.map_apply hm ht, ← Measure.tsum_indicator_apply_singleton μ _ (hm ht),
    ← Measure.tsum_indicator_apply_singleton ν _ (hm hs),
    ← Measure.tsum_indicator_apply_singleton μ _ (hm hs),
    ← Measure.tsum_indicator_apply_singleton ν _ (hm ht), ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  refine (tsum_le_tsum fun n ↦ tsum_le_tsum fun k ↦ ?_).trans_eq tsum_comm
  -- Only pairs `k ∈ s`, `n ∈ t` contribute, and for those `k ≤ n`.
  by_cases hk : k ∈ (Nat.cast : ℕ → ℝ) ⁻¹' s
  · by_cases hn : n ∈ (Nat.cast : ℕ → ℝ) ⁻¹' t
    · simp only [indicator_of_mem hk, indicator_of_mem hn]
      exact h k n (by exact_mod_cast hst _ hk _ hn)
    · simp [indicator_of_notMem hn]
  · simp [indicator_of_notMem hk]

/-! ### Dirac laws -/

/-- Dirac laws are in the likelihood ratio order in the order of their atoms: `δ_a ≤lr δ_b` for
`a ≤ b`. -/
theorem likelihoodRatioLE_dirac_dirac {a b : ℝ} (hab : a ≤ b) :
    LikelihoodRatioLE (Measure.dirac a) (Measure.dirac b) := by
  refine likelihoodRatioLE_iff_measure_mul_le.2 fun s t hs ht hst ↦ ?_
  rw [Measure.dirac_apply' _ ht, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ ht]
  by_cases hat : a ∈ t
  · by_cases hbs : b ∈ s
    · -- `b ∈ s` lies below `a ∈ t`, so `a = b` lies in both sets.
      have hba : b = a := le_antisymm (hst b hbs a hat) hab
      subst hba
      simp [indicator_of_mem hat, indicator_of_mem hbs]
    · simp [indicator_of_notMem hbs]
  · simp [indicator_of_notMem hat]

/-! ### Poisson and binomial laws -/

/-- **Poisson laws increase in the likelihood ratio order with the rate**, including the rate `0`:
the ratio of the point masses at `k` of rates `s` and `r` is `(s / r) ^ k e ^ (r - s)`. -/
theorem likelihoodRatioLE_map_cast_poissonMeasure {r s : ℝ≥0} (hrs : r ≤ s) :
    LikelihoodRatioLE ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))
      ((poissonMeasure s).map (Nat.cast : ℕ → ℝ)) := by
  refine likelihoodRatioLE_map_natCast_of_forall fun k n hkn ↦ ?_
  simp only [poissonMeasure_singleton]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `r ^ n s ^ k ≤ r ^ k s ^ n`, since `r ^ (n - k) ≤ s ^ (n - k)`.
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have key : (r : ℝ) ^ (k + d) * s ^ k ≤ r ^ k * s ^ (k + d) := by
    calc (r : ℝ) ^ (k + d) * s ^ k = r ^ k * s ^ k * r ^ d := by ring
      _ ≤ r ^ k * s ^ k * s ^ d := by gcongr
      _ = r ^ k * s ^ (k + d) := by ring
  calc exp (-r) * r ^ (k + d) / ((k + d).factorial : ℝ) * (exp (-s) * s ^ k / k.factorial)
      = exp (-r) * exp (-s) / ((k + d).factorial * k.factorial) * (r ^ (k + d) * s ^ k) := by
        ring
    _ ≤ exp (-r) * exp (-s) / ((k + d).factorial * k.factorial) * (r ^ k * s ^ (k + d)) := by
        gcongr
    _ = exp (-r) * r ^ k / k.factorial * (exp (-s) * s ^ (k + d) / (k + d).factorial) := by
        ring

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
      (by nlinarith [show (p : ℝ) ≤ q from hpq]) d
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

/-! ### Gamma and Gaussian laws -/

/-- **Gamma laws increase in the likelihood ratio order with the shape and decrease with the
rate**: `gammaMeasure a r ≤lr gammaMeasure b s` for `0 < a ≤ b` and `0 < s ≤ r`. On `(0, ∞)` the
density ratio is a positive multiple of `x ^ (b - a) e ^ ((r - s) x)`. -/
theorem likelihoodRatioLE_gammaMeasure {a b r s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s)
    (hsr : s ≤ r) : LikelihoodRatioLE (gammaMeasure a r) (gammaMeasure b s) := by
  have := isProbabilityMeasure_gammaMeasure ha (hs.trans_le hsr)
  have := isProbabilityMeasure_gammaMeasure (ha.trans_le hab) hs
  refine likelihoodRatioLE_withDensity_of_forall (f := (Ioi 0).indicator (gammaPDF a r))
    (g := (Ioi 0).indicator (gammaPDF b s))
    ((Probability.measurable_gammaPDF a r).indicator measurableSet_Ioi).aemeasurable
    ((Probability.measurable_gammaPDF b s).indicator measurableSet_Ioi).aemeasurable
    ((Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r).trans
      (withDensity_indicator measurableSet_Ioi _).symm)
    ((Probability.gammaMeasure_eq_withDensity_restrict_Ioi b s).trans
      (withDensity_indicator measurableSet_Ioi _).symm) fun x y hxy ↦ ?_
  by_cases hx : 0 < x
  swap
  · simp [indicator_of_notMem (show x ∉ Ioi 0 from hx)]
  have hy : 0 < y := hx.trans_le hxy
  have hΓa := Gamma_pos_of_pos ha
  have hΓb := Gamma_pos_of_pos (ha.trans_le hab)
  have hr : 0 < r := hs.trans_le hsr
  have hC (c e z : ℝ) (hc : 0 < c) (hz : 0 < z) (hΓ : 0 < Gamma e) :
      0 ≤ c ^ e / Gamma e * z ^ (e - 1) * exp (-(c * z)) :=
    mul_nonneg (mul_nonneg (div_nonneg (rpow_nonneg hc.le e) hΓ.le) (rpow_nonneg hz.le _))
      (exp_pos _).le
  rw [indicator_of_mem (mem_Ioi.2 hy) (gammaPDF a r),
    indicator_of_mem (mem_Ioi.2 hx) (gammaPDF b s),
    indicator_of_mem (mem_Ioi.2 hx) (gammaPDF a r),
    indicator_of_mem (mem_Ioi.2 hy) (gammaPDF b s),
    gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hy.le, gammaPDF_of_nonneg hx.le,
    gammaPDF_of_nonneg hy.le, ← ENNReal.ofReal_mul (hC r a y hr hy hΓa),
    ← ENNReal.ofReal_mul (hC r a x hr hx hΓa)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `x ^ (b - 1) y ^ (a - 1) ≤ x ^ (a - 1) y ^ (b - 1)` and `e ^ (-r y - s x) ≤ e ^ (-r x - s y)`.
  have hpow : x ^ (b - 1) * y ^ (a - 1) ≤ x ^ (a - 1) * y ^ (b - 1) := by
    rw [show b - 1 = a - 1 + (b - a) by ring, rpow_add hx, rpow_add hy]
    have := mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le hxy (sub_nonneg.2 hab))
      (mul_nonneg (rpow_nonneg hx.le (a - 1)) (rpow_nonneg hy.le (a - 1)))
    linarith
  have hexp : exp (-(r * y)) * exp (-(s * x)) ≤ exp (-(r * x)) * exp (-(s * y)) := by
    rw [← exp_add, ← exp_add, exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.2 hsr) (sub_nonneg.2 hxy)]
  calc r ^ a / Gamma a * y ^ (a - 1) * exp (-(r * y)) *
        (s ^ b / Gamma b * x ^ (b - 1) * exp (-(s * x)))
      = r ^ a / Gamma a * (s ^ b / Gamma b) * (x ^ (b - 1) * y ^ (a - 1)) *
          (exp (-(r * y)) * exp (-(s * x))) := by ring
    _ ≤ r ^ a / Gamma a * (s ^ b / Gamma b) * (x ^ (a - 1) * y ^ (b - 1)) *
          (exp (-(r * x)) * exp (-(s * y))) := by gcongr
    _ = r ^ a / Gamma a * x ^ (a - 1) * exp (-(r * x)) *
          (s ^ b / Gamma b * y ^ (b - 1) * exp (-(s * y))) := by ring

/-- **Gaussian laws of a common variance increase in the likelihood ratio order with the mean**,
including variance `0`, where they are Dirac laws. For `v ≠ 0` the density ratio is a positive
multiple of `exp ((m₂ - m₁) x / v)`. -/
theorem likelihoodRatioLE_gaussianReal {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (v : ℝ≥0) :
    LikelihoodRatioLE (gaussianReal m₁ v) (gaussianReal m₂ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using likelihoodRatioLE_dirac_dirac hm
  refine likelihoodRatioLE_withDensity_of_forall (measurable_gaussianPDF _ _).aemeasurable
    (measurable_gaussianPDF _ _).aemeasurable (gaussianReal_of_var_ne_zero _ hv)
    (gaussianReal_of_var_ne_zero _ hv) fun x y hxy ↦ ?_
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [gaussianPDFReal, mul_mul_mul_comm _ (exp _), ← exp_add]
  have hv' : (0 : ℝ) < 2 * v := by positivity
  -- `(x - m₁)² + (y - m₂)² ≤ (y - m₁)² + (x - m₂)²`, since the difference is `2 (m₂ - m₁) (y - x)`.
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hv']
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hxy)]

end TauCeti
