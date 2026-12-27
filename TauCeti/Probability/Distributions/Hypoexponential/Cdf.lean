/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Hypoexponential.PDF
public import TauCeti.Probability.Cdf
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Data.Nat.Factorial.BigOperators
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# The cdf of hypoexponential laws

For a nonempty family of positive rates, the hypoexponential cdf is continuous, vanishes on
`(-∞, 0]`, increases strictly on `[0, ∞)`, and stays below one at every finite point. These
properties follow from absolute continuity and the exact support `[0, ∞)`, so they hold for
arbitrary repeated rates. They make the quantile the unique positive root of the cdf.

The cdf also has a closed form. Integrating the density of
`TauCeti.Probability.hypoexponentialPDFReal_eq_sum_gammaPDFReal` term by term writes it as the
combination `∑ ρ, ∑ k, A ρ k / ρ ^ k * P(k, ρ * x)` of Erlang cdfs, where `ρ` runs over the
distinct rates, `1 ≤ k` is at most the multiplicity of `ρ`, and `A ρ k` are the partial-fraction
coefficients `TauCeti.Probability.hypoexponentialCoeff r ρ k`. For integer shape `k`,
`P(k, y) = 1 - exp (-y) * ∑ j < k, y ^ j / j!`, and the weights `A ρ k / ρ ^ k` sum to one, so
for `x ≥ 0`

`F x = 1 - ∑ ρ, ∑ k, A ρ k / ρ ^ k * exp (-(ρ * x)) * ∑ j < k, (ρ * x) ^ j / j!`.

## Main results

* `TauCeti.Probability.strictMonoOn_cdf_hypoexponentialMeasure`: the cdf increases strictly on
  `[0, ∞)`.
* `TauCeti.Probability.cdf_hypoexponentialMeasure_eq_integral`: the cdf as the integral of the
  density.
* `TauCeti.Probability.cdf_hypoexponentialMeasure_eq_sum_regularizedGamma`: the cdf as a
  combination of Erlang cdfs.
* `TauCeti.Probability.cdf_hypoexponentialMeasure_eq`: the closed-form cdf.
* `TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective`: the closed form for pairwise
  distinct rates, `1 - ∑ i, exp (-(r i * x)) * ∏ j ≠ i, r j / (r j - r i)`.

* `TauCeti.Probability.cdf_hypoexponentialMeasure_succ_mul`: for rates `r, 2r, …, nr`,
  the cdf at `x ≥ 0` simplifies to `(1 - exp (-(r * x))) ^ n`.

## References

* S. M. Ross, *Introduction to Probability Models*, 12th ed., Academic Press (2019), Chapter 5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {x : ℝ}

/-- A nonempty hypoexponential cdf with positive rates is continuous. -/
theorem continuous_cdf_hypoexponentialMeasure (hr : ∀ i, 0 < r i) :
    Continuous (cdf (hypoexponentialMeasure r)) := by
  let _ := isProbabilityMeasure_hypoexponentialMeasure hr
  exact Measure.continuous_cdf_of_noAtoms _

/-- A nonempty hypoexponential cdf with positive rates increases strictly on `[0, ∞)`. -/
theorem strictMonoOn_cdf_hypoexponentialMeasure (hr : ∀ i, 0 < r i) :
    StrictMonoOn (cdf (hypoexponentialMeasure r)) (Ici 0) := by
  let _ := isProbabilityMeasure_hypoexponentialMeasure hr
  exact Measure.strictMonoOn_cdf_of_subset_support _ ordConnected_Ici
    (support_hypoexponentialMeasure hr).symm.subset

/-- A nonempty hypoexponential cdf vanishes at and below zero. -/
@[simp]
theorem cdf_hypoexponentialMeasure_of_nonpos (hr : ∀ i, 0 < r i) (hx : x ≤ 0) :
    cdf (hypoexponentialMeasure r) x = 0 := by
  let _ := isProbabilityMeasure_hypoexponentialMeasure hr
  rw [cdf_eq_real, measureReal_def, measure_mono_null
    (fun y hy ↦ not_lt.2 ((mem_Iic.1 hy).trans hx)) (ae_iff.1 (ae_pos_hypoexponentialMeasure r)),
    ENNReal.toReal_zero]

/-- A nonempty hypoexponential cdf with positive rates is positive exactly above zero. -/
@[simp]
theorem cdf_hypoexponentialMeasure_pos_iff (hr : ∀ i, 0 < r i) :
    0 < cdf (hypoexponentialMeasure r) x ↔ 0 < x := by
  refine ⟨fun h ↦ not_le.1 fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simp [cdf_hypoexponentialMeasure_of_nonpos hr hx] at h
  · rw [← cdf_hypoexponentialMeasure_of_nonpos hr le_rfl]
    exact strictMonoOn_cdf_hypoexponentialMeasure hr self_mem_Ici hx.le hx

/-- A nonempty hypoexponential cdf with positive rates is below one at every finite point. -/
theorem cdf_hypoexponentialMeasure_lt_one (hr : ∀ i, 0 < r i) (x : ℝ) :
    cdf (hypoexponentialMeasure r) x < 1 :=
  Measure.cdf_lt_one_of_strictMonoOn_Ici _ (strictMonoOn_cdf_hypoexponentialMeasure hr) x

/-! ### The closed form -/

section ClosedForm

open scoped Finset Nat

/-- For positive rates, the hypoexponential cdf at `x` is the integral of the density over
`(-∞, x]`. -/
theorem cdf_hypoexponentialMeasure_eq_integral (hr : ∀ i, 0 < r i) (x : ℝ) :
    cdf (hypoexponentialMeasure r) x = ∫ t in Iic x, hypoexponentialPDFReal r t := by
  let _ := isProbabilityMeasure_hypoexponentialMeasure hr
  rw [cdf_eq_real, hypoexponentialMeasure_eq_withDensity, measureReal_def,
    withDensity_apply _ measurableSet_Iic]
  simp only [hypoexponentialPDF_eq_ofReal]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hypoexponentialPDFReal_nonneg r))
    (by fun_prop)]

/-- **The hypoexponential cdf as a signed Erlang combination.** For positive rates, the
hypoexponential cdf is the signed linear combination of the Erlang cdfs `P(k, ρ * x)` with the
partial-fraction weights
`A ρ k / ρ ^ k` of `TauCeti.Probability.hypoexponentialPDFReal_eq_sum_gammaPDFReal`. No sign
hypothesis on `x` is needed, since both sides vanish on `(-∞, 0]`. -/
theorem cdf_hypoexponentialMeasure_eq_sum_regularizedGamma (hr : ∀ i, 0 < r i) (x : ℝ) :
    cdf (hypoexponentialMeasure r) x = ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
      hypoexponentialCoeff r ρ k / ρ ^ k * regularizedGamma k (ρ * x) := by
  have hρ : ∀ ρ ∈ Finset.univ.image r, 0 < ρ := fun ρ hρ ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
    exact hr i
  have hk : ∀ ρ, ∀ k ∈ Finset.Icc 1 #{i | r i = ρ}, (0 : ℝ) < k := fun _ k hk ↦
    Nat.cast_pos.2 (Nat.zero_lt_one.trans_le (Finset.mem_Icc.1 hk).1)
  have hint : ∀ ρ ∈ Finset.univ.image r, ∀ k ∈ Finset.Icc 1 #{i | r i = ρ},
      IntegrableOn (fun t ↦ hypoexponentialCoeff r ρ k / ρ ^ k * gammaPDFReal k ρ t) (Iic x) :=
    fun ρ hρ' k hk' ↦ ((integrable_gammaPDFReal (hk ρ k hk') (hρ ρ hρ')).const_mul _).integrableOn
  rw [cdf_hypoexponentialMeasure_eq_integral hr,
    integral_congr_ae (ae_restrict_of_ae (hypoexponentialPDFReal_ae_eq_sum_gammaPDFReal hr)),
    integral_finsetSum _ fun ρ hρ' ↦ integrable_finsetSum _ (hint ρ hρ')]
  refine Finset.sum_congr rfl fun ρ hρ' ↦ ?_
  rw [integral_finsetSum _ (hint ρ hρ')]
  refine Finset.sum_congr rfl fun k hk' ↦ ?_
  rw [integral_const_mul, ← cdf_gammaMeasure_eq_integral (hk ρ k hk') (hρ ρ hρ'),
    cdf_gammaMeasure_eq (hk ρ k hk') (hρ ρ hρ')]

/-- **The closed-form hypoexponential cdf.** For a nonempty family of positive rates and
`x ≥ 0`,

`F x = 1 - ∑ ρ, ∑ k ∈ [1, m ρ], A ρ k / ρ ^ k * exp (-(ρ * x)) * ∑ j < k, (ρ * x) ^ j / j!`,

where `ρ` runs over the distinct rates, `m ρ` is the multiplicity of `ρ` and
`A ρ k = hypoexponentialCoeff r ρ k`. Below zero the cdf vanishes by
`TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos`. -/
theorem cdf_hypoexponentialMeasure_eq (hr : ∀ i, 0 < r i) (hx : 0 ≤ x) :
    cdf (hypoexponentialMeasure r) x =
      1 - ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
        hypoexponentialCoeff r ρ k / ρ ^ k * exp (-(ρ * x)) *
          ∑ j ∈ Finset.range k, (ρ * x) ^ j / j ! := by
  rw [cdf_hypoexponentialMeasure_eq_sum_regularizedGamma hr, eq_sub_iff_add_eq,
    ← Finset.sum_add_distrib, ← sum_hypoexponentialCoeff_div_pow fun i ↦ (hr i).ne']
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [regularizedGamma_natCast (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hk).1)
    (mul_nonneg (hr i).le hx)]
  ring

/-- **Distinct rates.** For pairwise distinct positive rates and `x ≥ 0`, the cdf is
`1 - ∑ i, exp (-(r i * x)) * ∏ j ≠ i, r j / (r j - r i)`. -/
theorem cdf_hypoexponentialMeasure_of_injective [DecidableEq ι]
    (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) (hx : 0 ≤ x) :
    cdf (hypoexponentialMeasure r) x =
      1 - ∑ i, exp (-(r i * x)) * ∏ j ∈ Finset.univ.erase i, r j / (r j - r i) := by
  rw [cdf_hypoexponentialMeasure_eq hr hx, Finset.sum_image fun i _ j _ h ↦ hinj h]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_assoc (_ / _)]
  rw [sum_hypoexponentialCoeff_div_pow_mul_of_injective hinj (hr i).ne' fun k ↦
    exp (-(r i * x)) * ∑ j ∈ Finset.range k, (r i * x) ^ j / j !]
  simp [mul_comm]

end ClosedForm

open Finset in
/-- For rates `r, 2r, …, nr`, the sum has the same cdf on the nonnegative half-line as the
maximum of `n` independent exponential variables of rate `r`. For `n = 0` the sum is zero. -/
theorem cdf_hypoexponentialMeasure_succ_mul (n : ℕ) {r : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    cdf (hypoexponentialMeasure (fun i : Fin n ↦ ((i.val : ℝ) + 1) * r)) x =
      (1 - exp (-(r * x))) ^ n := by
  by_cases hn : n = 0
  · subst n
    rw [hypoexponentialMeasure_of_isEmpty, cdf_eq_real, measureReal_def,
      Measure.dirac_apply_of_mem (Set.mem_Iic.mpr hx)]
    simp
  have : NeZero n := ⟨hn⟩
  rw [cdf_hypoexponentialMeasure_of_injective (fun _ ↦ by positivity) (fun i j hij ↦
    Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel (mul_right_cancel₀ hr.ne' hij)))) hx]
  have he (i : Fin n) :
      ∏ j ∈ univ.erase i, ((j.val : ℝ) + 1) * r /
          (((j.val : ℝ) + 1) * r - ((i.val : ℝ) + 1) * r) =
        (-1 : ℝ) ^ i.val * n.choose (i.val + 1) := by
    have he : (univ.erase i).map Fin.valEmbedding = (range n).erase i.val := by
      rw [map_erase, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
      rfl
    rw [← Nat.prod_erase_add_one_div_sub (R := ℝ) i.isLt, ← he, prod_map]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← sub_mul, add_sub_add_right_eq_sub, mul_div_mul_right _ _ hr.ne']
    rfl
  conv_rhs => rw [sub_eq_add_neg, add_comm, add_pow, sum_range_succ', add_comm]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [he, neg_pow (exp _), ← exp_natCast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
    show ((i.val : ℝ) + 1) * -(r * x) = -(((i.val : ℝ) + 1) * r * x) by ring]
  ring

end TauCeti.Probability
