/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.AbelSummation
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

/-!
# Abel summation for norm-indexed summatory functions

Mathlib's `sum_mul_eq_sub_sub_integral_mul` is Abel summation for a sequence indexed by the natural
numbers.  The counting arguments for ideal-indexed Dirichlet series instead sum a weight over a
carrier indexed by ideals or by height-one primes, cut off inclusively by the absolute norm.
This file supplies the bridge: the weight is regrouped into its norm fibres, Mathlib's identity is
applied to the resulting sequence, and the answer is read back as an equation between
`TauCeti.summatory` functions.

The bridge is stated for a general Northcott index `N : ι → ℕ`, so that it applies to both the
ideal carrier and the prime carrier.  The integral runs over the half-open interval `Set.Ioc`,
so each boundary term is counted exactly once.

Mathlib's exact finite identity is consumed, not restated; only the norm-indexed bridges are added.
The two prime identities below are the finite input to the transfer `ϑ(x) ∼ δx ⟹ π(x) ∼ δ Li(x)`
of `TauCeti/NumberTheory/ArithmeticDirichletSeries/Transfer.lean`, which estimates the integrals
appearing here.

## Main results

* `TauCeti.summatory_mul_eq_sub_sub_integral_mul`: Abel summation between two real
  cutoffs for a weight of the form `i ↦ w i * g (N i)`.
* `TauCeti.summatory_mul_eq_sub_integral_mul_of_le`: Abel summation from a real lower bound.
* `TauCeti.idealSummatory_mul_eq_sub_integral_mul`: the cutoff-`1` form for nonzero ideals.
* `TauCeti.primeSummatory_mul_eq_sub_integral_mul`: the cutoff-`2` form for the height-one primes
  of a number field.
* `TauCeti.primeSummatory_div_log_eq_div_log_add_integral`: its instance against `1 / log`,
  `∑_{N𝔭 ≤ x} w(𝔭) / log N𝔭 = A(x) / log x + ∫_2^x A(t) / (t log² t) dt`.
* `TauCeti.norm_summatory_mul_cpow_le_of_summatory_le`: an imaginary-power twist preserves a
  positive power bound for partial sums, with an explicit constant.
* `TauCeti.summatory_mul_rpow_neg_le`: a partial-sum bound `C t ^ β` gives an explicit bound for
  the partial sums twisted by `(N i) ^ (-α)`, `α ≥ 0`.
* `TauCeti.integrableOn_rpow_smul_summatory` and `TauCeti.hasSum_rpow_neg_smul`: if
  `∑ᵢ (N i) ^ (-α) • w i` converges absolutely, `α > 0`, and `N ≥ 1`, then its sum is the
  absolutely convergent integral `α ∫_1^∞ t ^ (-α - 1) • A(t) dt`.
* `TauCeti.integrableOn_mul_summatory`: a summatory function times an integrable factor is
  integrable on a compact interval, so the integrals above are genuine.
* `TauCeti.summatory_mul_le_of_summatory_le` and `TauCeti.tsum_mul_le_of_summatory_le`: for a
  nonnegative nonincreasing `g` and a carrier whose indices all have `N`-value at least `a`,
  an upper bound `C` on the partial sums of `w` gives the upper bound `C * g a` for the twisted
  partial sums and series.  This is how an eventual comparison of
  counting functions becomes a comparison of Dirichlet series uniform in `s`.
* `TauCeti.primeTheta_eq_log_mul_primeCount_sub_integral` and
  `TauCeti.primeCount_eq_primeTheta_div_log_add_integral`: the two exact Abel identities relating
  the weighted and unweighted prime counts,
  `ϑ(x) = π(x) log x - ∫_2^x π(t)/t dt` and `π(x) = ϑ(x)/log x + ∫_2^x ϑ(t)/(t log²t) dt`.
  Both hold for every real cutoff; below `2` all three terms vanish.

## References

* H. Davenport, *Multiplicative Number Theory*, Chapter 1.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapter I.2.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped nonZeroDivisors NumberField
open IsDedekindDomain

variable {ι : Type*} (N : ι → ℕ) [Northcott N] {𝕜 : Type*} [RCLike 𝕜]

/-! ### Regrouping a weight into its norm fibres -/

/-- The sequence of fibre sums attached to a weight: the total weight of the indices of
`N`-value exactly `n`.  This is the sequence handed to Mathlib's Abel summation. -/
private noncomputable def normFiberSum (w : ι → 𝕜) (n : ℕ) : 𝕜 :=
  ∑ i ∈ normLE N (n : ℝ) with N i = n, w i

private theorem normFiberSum_eq_sum_filter (w : ι → 𝕜) (n : ℕ) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    normFiberSum N w n = ∑ i ∈ normLE N x with N i = n, w i := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, mem_normLE, and_congr_left_iff]
  rintro rfl
  simp [hx]

private theorem normFiberSum_mul (w : ι → 𝕜) (g : ℝ → 𝕜) (n : ℕ) :
    normFiberSum N (fun i ↦ w i * g (N i)) n = g n * normFiberSum N w n := by
  simp only [normFiberSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.mp hi).2, mul_comm]

/-- A summatory function is the partial sum of the sequence of fibre sums. -/
private theorem summatory_eq_sum_Icc_normFiberSum (w : ι → 𝕜) {x : ℝ} (hx : 0 ≤ x) :
    summatory N w x = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, normFiberSum N w n := by
  have hmaps : ∀ i ∈ normLE N x, N i ∈ Finset.Icc 0 ⌊x⌋₊ := fun i hi ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ((mem_normLE N).mp hi)⟩
  rw [summatory_apply, ← Finset.sum_fiberwise_of_maps_to hmaps w]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  exact (normFiberSum_eq_sum_filter N w n
    (le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le hx))).symm

private theorem sum_Ioc_normFiberSum (w : ι → 𝕜) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, normFiberSum N w n = summatory N w b - summatory N w a := by
  have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have hdisj : Disjoint (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) (Finset.Icc 0 ⌊a⌋₊) := by
    refine Finset.disjoint_left.mpr fun n hn hn' ↦ ?_
    simp only [Finset.mem_Ioc] at hn
    simp only [Finset.mem_Icc] at hn'
    omega
  have hunion : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ∪ Finset.Icc 0 ⌊a⌋₊ = Finset.Icc 0 ⌊b⌋₊ := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [summatory_eq_sum_Icc_normFiberSum N w (ha.trans hab),
    summatory_eq_sum_Icc_normFiberSum N w ha, eq_sub_iff_add_eq, ← Finset.sum_union hdisj, hunion]

/-! ### Abel summation over a Northcott carrier -/

/-- The nonnegative-cutoff case of `summatory_mul_eq_sub_sub_integral_mul`: Mathlib's
`sum_mul_eq_sub_sub_integral_mul` read through the norm fibres of `N`. -/
private theorem summatory_mul_eq_sub_sub_integral_mul_of_nonneg (w : ι → 𝕜) {g : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hg_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t)
    (hg_int : IntegrableOn (deriv g) (Set.Icc a b)) :
    summatory N (fun i ↦ w i * g (N i)) b - summatory N (fun i ↦ w i * g (N i)) a =
      g b * summatory N w b - g a * summatory N w a -
        ∫ t in Set.Ioc a b, deriv g t * summatory N w t := by
  have key := sum_mul_eq_sub_sub_integral_mul (normFiberSum N w) ha hab hg_diff hg_int
  have hL : ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g (n : ℝ) * normFiberSum N w n =
      summatory N (fun i ↦ w i * g (N i)) b - summatory N (fun i ↦ w i * g (N i)) a := by
    simp_rw [← normFiberSum_mul N w g]
    exact sum_Ioc_normFiberSum N _ ha hab
  have hI : ∫ t in Set.Ioc a b, deriv g t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, normFiberSum N w n =
      ∫ t in Set.Ioc a b, deriv g t * summatory N w t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [summatory_eq_sum_Icc_normFiberSum N w (ha.trans ht.1.le)]
  rw [hL, ← summatory_eq_sum_Icc_normFiberSum N w (ha.trans hab),
    ← summatory_eq_sum_Icc_normFiberSum N w ha, hI] at key
  exact key

/-- **Integrability against a summatory function.**  A summatory function, multiplied by a factor
integrable on a compact interval, is integrable there.  Below the cutoff `0` the summatory function
vanishes, since `N` takes natural values. -/
theorem integrableOn_mul_summatory (w : ι → 𝕜) {f : ℝ → 𝕜} {a b : ℝ}
    (hf : IntegrableOn f (Set.Icc a b)) :
    IntegrableOn (fun t ↦ f t * summatory N w t) (Set.Icc a b) := by
  rcases le_or_gt 0 a with ha | ha
  · exact (integrableOn_mul_sum_Icc (normFiberSum N w) ha hf).congr_fun
      (fun t ht ↦ by rw [summatory_eq_sum_Icc_normFiberSum N w (ha.trans ht.1)]) measurableSet_Icc
  · have hneg : IntegrableOn (fun t ↦ f t * summatory N w t) (Set.Ico a 0) :=
      (integrableOn_zero (μ := volume)).congr_fun (fun t ht ↦ by
        rw [summatory_eq_zero_of_neg N ht.2, mul_zero])
        measurableSet_Ico
    have hpos : IntegrableOn (fun t ↦ f t * summatory N w t) (Set.Icc 0 b) :=
      (integrableOn_mul_sum_Icc (normFiberSum N w) le_rfl
        (hf.mono_set (Set.Icc_subset_Icc_left ha.le))).congr_fun
        (fun t ht ↦ by rw [summatory_eq_sum_Icc_normFiberSum N w ht.1]) measurableSet_Icc
    refine (hneg.union hpos).mono_set fun t ht ↦ ?_
    rcases lt_or_ge t 0 with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2⟩

/-- **Abel summation for a norm-indexed summatory function.**  For a weight `w` on the index type
and a function `g` differentiable on `[a, b]`, the summatory function of the twisted weight
`i ↦ w i * g (N i)` between the inclusive cutoffs `a` and `b` is the boundary term
`g b · A(b) - g a · A(a)` minus the integral of `g' · A`, where `A = summatory N w`.

This is Mathlib's `sum_mul_eq_sub_sub_integral_mul` read through the norm fibres of `N`.  Below the
cutoff `0` every summatory function vanishes, so no sign condition on `a` is needed. -/
theorem summatory_mul_eq_sub_sub_integral_mul (w : ι → 𝕜) {g : ℝ → 𝕜} {a b : ℝ}
    (hab : a ≤ b) (hg_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t)
    (hg_int : IntegrableOn (deriv g) (Set.Icc a b)) :
    summatory N (fun i ↦ w i * g (N i)) b - summatory N (fun i ↦ w i * g (N i)) a =
      g b * summatory N w b - g a * summatory N w a -
        ∫ t in Set.Ioc a b, deriv g t * summatory N w t := by
  rcases le_or_gt 0 a with ha | ha
  · exact summatory_mul_eq_sub_sub_integral_mul_of_nonneg N w ha hab hg_diff hg_int
  have hz : ∀ {x : ℝ}, x < 0 → ∀ v : ι → 𝕜, summatory N v x = 0 := fun hx v ↦
    summatory_eq_zero_of_neg N hx v
  rcases lt_or_ge b 0 with hb | hb
  · rw [hz hb, hz hb, hz ha, hz ha, setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ ↦ (0 : 𝕜)) fun t ht ↦ by rw [hz (ht.2.trans_lt hb), mul_zero]]
    simp
  · have key := summatory_mul_eq_sub_sub_integral_mul_of_nonneg N w le_rfl hb
      (fun t ht ↦ hg_diff t ⟨ha.le.trans ht.1, ht.2⟩)
      (hg_int.mono_set (Set.Icc_subset_Icc_left ha.le))
    rw [summatory_mul_eq_mul_summatory_of_le N (a := 0) (fun i ↦ Nat.cast_nonneg _) w g] at key
    have hint := integrableOn_mul_summatory N w hg_int
    have h0 : ∫ t in Set.Ioc a 0, deriv g t * summatory N w t = 0 := by
      rw [integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by rw [hz ht.2, mul_zero]
    have hsplit : ∫ t in Set.Ioc a b, deriv g t * summatory N w t =
        ∫ t in Set.Ioc 0 b, deriv g t * summatory N w t := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc ha.le hb, setIntegral_union
        (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right
          hb)))
        (hint.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha.le))), h0,
        zero_add]
    rw [hz ha (fun i ↦ w i * g (N i)), hz ha w, hsplit]
    linear_combination key

/-- Abel summation from a real cutoff `a` for a carrier all of whose indices have `N`-value at
least `a`. The boundary term at `a` cancels, because there the twisted weight is `g a` times the
untwisted one.

The identity holds for every cutoff `b`: below `a` all three terms vanish. -/
theorem summatory_mul_eq_sub_integral_mul_of_le {a : ℝ}
    (hN : ∀ i, a ≤ (N i : ℝ)) (w : ι → 𝕜) {g : ℝ → 𝕜} (b : ℝ)
    (hg_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t)
    (hg_int : IntegrableOn (deriv g) (Set.Icc a b)) :
    summatory N (fun i ↦ w i * g (N i)) b =
      g b * summatory N w b - ∫ t in Set.Ioc a b, deriv g t * summatory N w t := by
  rcases lt_or_ge b a with hb | hb
  · rw [summatory_eq_zero_of_lt N hN hb, summatory_eq_zero_of_lt N hN hb,
      Set.Ioc_eq_empty_of_le hb.le]
    simp
  · have key := summatory_mul_eq_sub_sub_integral_mul N w hb hg_diff hg_int
    rw [summatory_mul_eq_mul_summatory_of_le N hN w g] at key
    linear_combination key

/-! ### Imaginary-power twists -/

private theorem integrableOn_deriv_ofReal_cpow_neg (z : ℂ) (x : ℝ) :
    IntegrableOn (deriv fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Icc 1 x) := by
  refine (ContinuousOn.integrableOn_Icc fun t ht ↦ ?_).congr_fun
    (fun t ht ↦ (Complex.deriv_ofReal_cpow_const (-z)
      (show (0 : ℝ) < t by linarith [ht.1]).ne').symm) measurableSet_Icc
  exact continuousWithinAt_const.mul
    (Complex.continuousAt_ofReal_cpow_const t (-z - 1)
      (Or.inr (by linarith [ht.1]))).continuousWithinAt

private theorem norm_ofReal_cpow_neg (z : ℂ) (hz : z.re = 0) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (-z)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re, hz, neg_zero, Real.rpow_zero]

private theorem norm_deriv_ofReal_cpow_neg (z : ℂ) (hz : z.re = 0)
    {t : ℝ} (ht : 0 < t) :
    ‖deriv (fun u : ℝ ↦ (u : ℂ) ^ (-z)) t‖ = ‖z‖ * t⁻¹ := by
  have hneg : -z.re - 1 = (-1 : ℝ) := by rw [hz]; norm_num
  rw [Complex.deriv_ofReal_cpow_const (-z) ht.ne', norm_mul, norm_neg,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.neg_re, Complex.one_re, hneg,
    Real.rpow_neg_one]

/-- **The integral term of the Abel decomposition of an imaginary-power twist.** On `[1, x]` the
derivative of `t ↦ t ^ (-z)` has norm `‖z‖ / t`, so a partial-sum bound `C t ^ θ` integrates to
`(‖z‖ C / θ) x ^ θ`. The exponent is unchanged; the `1 / t` is what the integration absorbs. -/
private theorem norm_integral_deriv_ofReal_cpow_neg_mul_summatory_le (w : ι → ℂ)
    {C θ x : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ) (z : ℂ) (hz : z.re = 0) (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Set.Icc 1 x, ‖summatory N w t‖ ≤ C * t ^ θ) :
    ‖∫ t in Set.Ioc 1 x, deriv (fun t : ℝ ↦ (t : ℂ) ^ (-z)) t * summatory N w t‖ ≤
      (‖z‖ * C / θ) * x ^ θ := by
  rw [← intervalIntegral.integral_of_le hx]
  calc
    ‖∫ t in (1 : ℝ)..x, deriv (fun t : ℝ ↦ (t : ℂ) ^ (-z)) t * summatory N w t‖
        ≤ ∫ t in (1 : ℝ)..x, (‖z‖ * C) * t ^ (θ - 1) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hx ?_
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
          filter_upwards with t
          intro ht
          have ht0 : 0 < t := by linarith [ht.1]
          have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
          calc
            ‖deriv (fun t : ℝ ↦ (t : ℂ) ^ (-z)) t * summatory N w t‖ =
                ‖z‖ * t⁻¹ * ‖summatory N w t‖ := by
                  rw [norm_mul, norm_deriv_ofReal_cpow_neg z hz ht0]
            _ ≤ ‖z‖ * t⁻¹ * (C * t ^ θ) :=
                  mul_le_mul_of_nonneg_left (hC t (Set.Ioc_subset_Icc_self ht))
                    (mul_nonneg (norm_nonneg _) hinv)
            _ = ‖z‖ * C * t ^ (θ - 1) := by
              rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one]
              ring
    _ = (‖z‖ * C) * ((x ^ θ - 1) / θ) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow]
    _ ≤ (‖z‖ * C / θ) * x ^ θ := by
      have hzC : 0 ≤ ‖z‖ * C := mul_nonneg (norm_nonneg _) hC0
      calc
        (‖z‖ * C) * ((x ^ θ - 1) / θ) ≤ (‖z‖ * C) * (x ^ θ / θ) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hθ.le) hzC
        _ = (‖z‖ * C / θ) * x ^ θ := by ring

/-- **An imaginary-power Abel bound.** Suppose every index has `N`-value at least `1`, and the
partial sums of `w` are bounded by `C * t ^ θ` on `[1, x]` for a positive exponent `θ`. Twisting
the weight by `(N i) ^ (-z)` with `Re z = 0` preserves that exponent, at the cost of the explicit
factor `1 + ‖z‖ / θ`. -/
theorem norm_summatory_mul_cpow_le_of_summatory_le (hN : ∀ i, 1 ≤ (N i : ℝ)) (w : ι → ℂ)
    {C θ x : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ) (z : ℂ) (hz : z.re = 0)
    (hC : ∀ t ∈ Set.Icc 1 x, ‖summatory N w t‖ ≤ C * t ^ θ) :
    ‖summatory N (fun i ↦ w i * (N i : ℂ) ^ (-z)) x‖ ≤
      C * (1 + ‖z‖ / θ) * x ^ θ := by
  rcases eq_or_ne z 0 with rfl | -
  · simpa using hC x ⟨hx, le_rfl⟩
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-z)
  have hg_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ g t :=
    fun t ht ↦ differentiableAt_id.ofReal_cpow_const (-z)
      (by simpa only [id_eq] using (show t ≠ 0 by linarith [ht.1]))
  have hg_int : IntegrableOn (deriv g) (Set.Icc (1 : ℝ) x) :=
    integrableOn_deriv_ofReal_cpow_neg z x
  have hformula : summatory N (fun i ↦ w i * (N i : ℂ) ^ (-z)) x =
      g x * summatory N w x - ∫ t in Set.Ioc 1 x, deriv g t * summatory N w t := by
    have hcast : ∀ i, ((N i : ℝ) : ℂ) = (N i : ℂ) := fun _ ↦ by norm_num
    simpa only [g, hcast] using
      summatory_mul_eq_sub_integral_mul_of_le N hN w x hg_diff hg_int
  have hC0 : 0 ≤ C :=
    (norm_nonneg (summatory N w 1)).trans (by simpa using hC 1 ⟨le_rfl, hx⟩)
  have hbound_int :
      ‖∫ t in Set.Ioc 1 x, deriv g t * summatory N w t‖ ≤
        (‖z‖ * C / θ) * x ^ θ :=
    norm_integral_deriv_ofReal_cpow_neg_mul_summatory_le N w hx hθ z hz hC0 hC
  rw [hformula]
  calc
    ‖g x * summatory N w x - ∫ t in Set.Ioc 1 x, deriv g t * summatory N w t‖
        ≤ ‖g x‖ * ‖summatory N w x‖ +
          ‖∫ t in Set.Ioc 1 x, deriv g t * summatory N w t‖ := by
            simpa only [norm_mul] using
              (norm_sub_le (g x * summatory N w x)
                (∫ t in Set.Ioc 1 x, deriv g t * summatory N w t))
    _ ≤ C * x ^ θ + (‖z‖ * C / θ) * x ^ θ := by
      have hg_norm : ‖g x‖ = 1 := norm_ofReal_cpow_neg z hz (zero_lt_one.trans_le hx)
      rw [hg_norm, one_mul]
      exact add_le_add (hC x ⟨hx, le_rfl⟩) hbound_int
    _ = C * (1 + ‖z‖ / θ) * x ^ θ := by ring

/-! ### Negative real-power twists -/

/-- **A negative-power Abel bound.** Suppose every index has `N`-value at least `1`, and the
partial sums of a real weight `w` are at most `C * t ^ β` on `[1, x]`. Twisting the weight by
`(N i) ^ (-α)` with `α ≥ 0` gives partial sums at most
`C x ^ (β - α) + α C (x ^ (β - α) - 1) / (β - α)`.

For `β > α` this is `O(x ^ (β - α))`, and for `β < α` it is bounded uniformly in `x`. No sign
condition is imposed on `w`: only its partial sums are controlled. -/
theorem summatory_mul_rpow_neg_le (hN : ∀ i, 1 ≤ (N i : ℝ)) (w : ι → ℝ) {C α β x : ℝ}
    (hα : 0 ≤ α) (hβα : β ≠ α) (hx : 1 ≤ x)
    (hC : ∀ t ∈ Set.Icc 1 x, summatory N w t ≤ C * t ^ β) :
    summatory N (fun i ↦ w i * (N i : ℝ) ^ (-α)) x ≤
      C * x ^ (β - α) + α * C * ((x ^ (β - α) - 1) / (β - α)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hcont : ContinuousOn (fun t : ℝ ↦ -α * t ^ (-α - 1)) (Set.Icc 1 x) := fun t ht ↦
    ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).const_mul
      _).continuousWithinAt
  have hint : IntegrableOn (deriv fun u : ℝ ↦ u ^ (-α)) (Set.Icc 1 x) := by
    rw [Real.deriv_rpow_const']
    exact hcont.integrableOn_Icc
  rw [summatory_mul_eq_sub_integral_mul_of_le N hN w x
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt) hint,
    Real.deriv_rpow_const']
  -- The boundary term: `x ^ (-α) S(x) ≤ C x ^ (β - α)`.
  have hbdry : x ^ (-α) * summatory N w x ≤ C * x ^ (β - α) := by
    calc x ^ (-α) * summatory N w x ≤ x ^ (-α) * (C * x ^ β) :=
          mul_le_mul_of_nonneg_left (hC x ⟨hx, le_rfl⟩) (Real.rpow_nonneg hx0.le _)
      _ = C * x ^ (β - α) := by
          rw [sub_eq_add_neg, Real.rpow_add hx0]
          ring
  -- The integral term: `-g' = α t ^ (-α - 1) ≥ 0` against `S(t) ≤ C t ^ β`.
  have hS_int : IntegrableOn (fun t ↦ -α * t ^ (-α - 1) * summatory N w t) (Set.Ioc 1 x) :=
    (integrableOn_mul_summatory N w hcont.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hpow_int : IntegrableOn (fun t : ℝ ↦ -α * C * t ^ (β - α - 1)) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht ↦ ?_).mono_set Set.Ioc_subset_Icc_self
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).const_mul
      _).continuousWithinAt
  have hmono : ∫ t in Set.Ioc 1 x, -α * C * t ^ (β - α - 1) ≤
      ∫ t in Set.Ioc 1 x, -α * t ^ (-α - 1) * summatory N w t := by
    refine setIntegral_mono_on hpow_int hS_int measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have hle := mul_le_mul_of_nonpos_left (hC t (Set.Ioc_subset_Icc_self ht))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (Real.rpow_nonneg ht0.le (-α - 1)))
    calc -α * C * t ^ (β - α - 1) = -α * t ^ (-α - 1) * (C * t ^ β) := by
          rw [show β - α - 1 = (-α - 1) + β by ring, Real.rpow_add ht0]
          ring
      _ ≤ -α * t ^ (-α - 1) * summatory N w t := hle
  have hval : ∫ t in Set.Ioc 1 x, -α * C * t ^ (β - α - 1) =
      -(α * C * ((x ^ (β - α) - 1) / (β - α))) := by
    have hr : β - α - 1 ≠ -1 := fun h ↦ hβα (by linarith)
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨hr, by simp [Set.uIcc_of_le hx]⟩),
      sub_add_cancel, Real.one_rpow]
    ring
  linarith

/-! ### One-sided bounds for twisted sums -/

/-- **A one-sided Abel bound.**  Let every index have `N`-value at least the cutoff `a`, and
let `g` be nonincreasing on `[a, x]` with `0 ≤ g x`.  If the summatory function of a real weight `w`
is at most `C` at every cutoff in `[a, x]`, then the summatory function at `x` of the twisted weight
`i ↦ w i * g (N i)` is at most `C * g a`.

No sign condition is imposed on `w` or on `C`: only the partial sums of `w` are controlled. -/
theorem summatory_mul_le_of_summatory_le {a : ℝ} (hN : ∀ i, a ≤ N i) (w : ι → ℝ)
    {g : ℝ → ℝ} {C x : ℝ} (hx : a ≤ x) (hC : ∀ t ∈ Set.Icc a x, summatory N w t ≤ C)
    (hg_diff : ∀ t ∈ Set.Icc a x, DifferentiableAt ℝ g t)
    (hg_deriv : ∀ t ∈ Set.Icc a x, deriv g t ≤ 0) (hg_nonneg : 0 ≤ g x) :
    summatory N (fun i ↦ w i * g (N i)) x ≤ C * g a := by
  -- `g` is nonincreasing on `[a, x]`, so `deriv g` is integrable there.
  have hg_int : IntegrableOn (deriv g) (Set.Icc a x) := by
    refine (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 ?_
    have h := intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun t ↦ -g t) (g' := fun t ↦ -deriv g t) (a := a) (b := x)
      (fun t ht ↦ (hg_diff t ht).continuousAt.neg.continuousWithinAt)
      (fun t ht ↦ (hg_diff t ⟨ht.1.le, ht.2.le⟩).hasDerivAt.neg)
      (fun t ht ↦ neg_nonneg.2 (hg_deriv t ⟨ht.1.le, ht.2.le⟩))
    simpa using h.neg
  have key := summatory_mul_eq_sub_sub_integral_mul N w hx hg_diff hg_int
  rw [summatory_mul_eq_mul_summatory_of_le N hN w g] at key
  have hint : IntegrableOn (fun t ↦ deriv g t * summatory N w t) (Set.Ioc a x) :=
    (integrableOn_mul_summatory N w hg_int).mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc a x, deriv g t * C ≤
      ∫ t in Set.Ioc a x, deriv g t * summatory N w t :=
    setIntegral_mono_on ((hg_int.mono_set Set.Ioc_subset_Icc_self).mul_const C) hint
      measurableSet_Ioc fun t ht ↦ mul_le_mul_of_nonpos_left
        (hC t (Set.Ioc_subset_Icc_self ht)) (hg_deriv t (Set.Ioc_subset_Icc_self ht))
  have hftc : ∫ t in Set.Ioc a x, deriv g t = g x - g a := by
    rw [← intervalIntegral.integral_of_le hx]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t ht ↦ hg_diff t (by rwa [Set.uIcc_of_le hx] at ht))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).2 hg_int)
  rw [integral_mul_const, hftc] at hmono
  nlinarith [mul_le_mul_of_nonneg_left (hC x ⟨hx, le_rfl⟩) hg_nonneg]

/-- **A one-sided Abel bound for the full series.**  Let every index have `N`-value at least the
cutoff `a`.  If the summatory function of a real weight `w` is at most `C` at every cutoff
`t ≥ a`, and `g` is nonnegative and nonincreasing on `[a, ∞)`, then the sum of the summable twisted
family `i ↦ w i * g (N i)` is at most `C * g a`. No integrability of `deriv g` is assumed: it
follows from the monotonicity of `g`. -/
theorem tsum_mul_le_of_summatory_le {a : ℝ} (hN : ∀ i, a ≤ N i) (w : ι → ℝ)
    {g : ℝ → ℝ} {C : ℝ} (hC : ∀ t, a ≤ t → summatory N w t ≤ C)
    (hg_diff : ∀ t, a ≤ t → DifferentiableAt ℝ g t)
    (hg_deriv : ∀ t, a ≤ t → deriv g t ≤ 0) (hg_nonneg : ∀ t, a ≤ t → 0 ≤ g t)
    (hsum : Summable fun i ↦ w i * g (N i)) :
    ∑' i, w i * g (N i) ≤ C * g a := by
  refine le_of_tendsto (hsum.hasSum.tendsto_summatory N) ?_
  filter_upwards [Filter.eventually_ge_atTop a] with x hx
  exact summatory_mul_le_of_summatory_le N hN w hx (fun t ht ↦ hC t ht.1)
    (fun t ht ↦ hg_diff t ht.1) (fun t ht ↦ hg_deriv t ht.1) (hg_nonneg x hx)

/-! ### The full series as an integral of its summatory function -/

section Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}

/-- The contribution of the index `i` to `t ^ (-α - 1) • summatory N w t`: it lives on the ray
`[N i, ∞)`. -/
private noncomputable def summatoryRay (w : ι → E) (α : ℝ) (i : ι) : ℝ → E :=
  (Set.Ici (N i : ℝ)).indicator fun t ↦ t ^ (-α - 1) • w i

private theorem hasSum_summatoryRay (w : ι → E) (α t : ℝ) :
    HasSum (fun i ↦ summatoryRay N w α i t) (t ^ (-α - 1) • summatory N w t) := by
  rw [summatory_apply, Finset.smul_sum, ← Finset.sum_congr rfl fun i hi ↦
    Set.indicator_of_mem (Set.mem_Ici.mpr ((mem_normLE N).mp hi)) fun t : ℝ ↦ t ^ (-α - 1) • w i]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    Set.indicator_of_notMem (fun h ↦ hi ((mem_normLE N).mpr h)) _

omit [Northcott N] in
/-- On `(1, ∞)` the ray of `i` is, up to a null set, the ray `(max 1 (N i), ∞)`. -/
private theorem restrict_Ioi_one_restrict_Ici (i : ι) :
    (volume.restrict (Set.Ioi (1 : ℝ))).restrict (Set.Ici (N i : ℝ)) =
      volume.restrict (Set.Ioi (max 1 (N i : ℝ))) := by
  rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_comm, ← Set.Ioi_inter_Ioi]
  exact Measure.restrict_congr_set ((Filter.EventuallyEqSet.refl _ _).inter Ioi_ae_eq_Ici.symm)

omit [Northcott N] in
private theorem integrableOn_summatoryRay (w : ι → E) (hα : 0 < α) (i : ι) :
    IntegrableOn (summatoryRay N w α i) (Set.Ioi 1) := by
  rw [IntegrableOn, summatoryRay, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    restrict_Ioi_one_restrict_Ici]
  exact (integrableOn_Ioi_rpow_of_lt (by linarith)
    (zero_lt_one.trans_le (le_max_left _ _))).smul_const _

omit [Northcott N] in
private theorem integral_summatoryRay [CompleteSpace E] (w : ι → E) (hα : 0 < α) (i : ι) :
    ∫ t in Set.Ioi 1, summatoryRay N w α i t = α⁻¹ • max 1 (N i : ℝ) ^ (-α) • w i := by
  rw [summatoryRay, integral_indicator measurableSet_Ici, restrict_Ioi_one_restrict_Ici,
    integral_smul_const, integral_Ioi_rpow_of_lt (by linarith)
      (zero_lt_one.trans_le (le_max_left _ _)), smul_smul, sub_add_cancel, neg_div_neg_eq,
    div_eq_inv_mul]

/-- Only finitely many indices have `N i = 0`, so replacing `N i` by `max 1 (N i)` does not affect
summability. -/
private theorem summable_integral_norm_summatoryRay {w : ι → E} (hα : 0 < α)
    (h : Summable fun i ↦ ‖(N i : ℝ) ^ (-α) • w i‖) :
    Summable fun i ↦ ∫ t in Set.Ioi 1, ‖summatoryRay N w α i t‖ := by
  have hnorm (i : ι) : ∫ t in Set.Ioi 1, ‖summatoryRay N w α i t‖ =
      α⁻¹ • max 1 (N i : ℝ) ^ (-α) • ‖w i‖ := by
    rw [← integral_summatoryRay N (fun i ↦ ‖w i‖) hα i]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    by_cases hi : t ∈ Set.Ici (N i : ℝ)
    · simp only [summatoryRay, Set.indicator_of_mem hi, norm_smul, smul_eq_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)]
    · simp only [summatoryRay, Set.indicator_of_notMem hi, norm_zero]
  simp_rw [hnorm]
  refine Summable.const_smul _ (h.congr_cofinite ?_)
  filter_upwards [(Northcott.finite_le (h := N) 0).compl_mem_cofinite] with i hi
  have hi : (1 : ℝ) ≤ N i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h ↦ hi h.le
  rw [max_eq_right hi, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    smul_eq_mul]

include N in
private theorem countable_of_northcott : Countable ι :=
  Set.countable_univ_iff.mp <|
    (Set.countable_iUnion fun n : ℕ ↦ (Northcott.finite_le (h := N) n).countable).mono
      fun i _ ↦ Set.mem_iUnion.mpr ⟨N i, le_refl (N i)⟩

/-- If `∑ᵢ (N i) ^ (-α) • w i` converges absolutely for some `α > 0`, then
`t ↦ t ^ (-α - 1) • summatory N w t` is integrable on `(1, ∞)`. -/
theorem integrableOn_rpow_smul_summatory {w : ι → E} (hα : 0 < α)
    (h : Summable fun i ↦ ‖(N i : ℝ) ^ (-α) • w i‖) :
    IntegrableOn (fun t ↦ t ^ (-α - 1) • summatory N w t) (Set.Ioi 1) :=
  have := countable_of_northcott N
  integrable_of_hasSum_of_summable_integral_norm (integrableOn_summatoryRay N w hα)
    (summable_integral_norm_summatoryRay N hα h) (.of_forall (hasSum_summatoryRay N w α))

/-- **A Dirichlet series as the integral of its summatory function.** Let every index have `N`-value
at least `1`. If `∑ᵢ (N i) ^ (-α) • w i` converges absolutely for some `α > 0`, then its sum is
`α ∫_1^∞ t ^ (-α - 1) • A(t) dt`, where `A = summatory N w`.

No growth bound on `A` is assumed: each index is integrated over its own ray `[N i, ∞)`. For
complex sequences on `ℕ` and complex exponents, see
`LSeriesSummable.integral_summatory_mul_cpow`. -/
theorem hasSum_rpow_neg_smul [CompleteSpace E] (hN : ∀ i, 1 ≤ (N i : ℝ)) {w : ι → E} (hα : 0 < α)
    (h : Summable fun i ↦ ‖(N i : ℝ) ^ (-α) • w i‖) :
    HasSum (fun i ↦ (N i : ℝ) ^ (-α) • w i)
      (α • ∫ t in Set.Ioi 1, t ^ (-α - 1) • summatory N w t) := by
  have := countable_of_northcott N
  have key := (hasSum_integral_of_summable_integral_norm (integrableOn_summatoryRay N w hα)
    (summable_integral_norm_summatoryRay N hα h)).const_smul α
  simpa only [(hasSum_summatoryRay N w α _).tsum_eq, integral_summatoryRay N w hα,
    smul_inv_smul₀ hα.ne', max_eq_right (hN _)] using key

end Mellin

/-! ### The ideal and prime carriers of a number field -/

variable (K : Type*) [Field K] [NumberField K]

/-- Abel summation over the nonzero ideals of `𝓞 K`, from the cutoff `1`. -/
theorem idealSummatory_mul_eq_sub_integral_mul (w : (Ideal (𝓞 K))⁰ → 𝕜) {g : ℝ → 𝕜}
    (x : ℝ) (hg_diff : ∀ t ∈ Set.Icc 1 x, DifferentiableAt ℝ g t)
    (hg_int : IntegrableOn (deriv g) (Set.Icc 1 x)) :
    idealSummatory K (fun I ↦ w I * g (Ideal.absNorm (I : Ideal (𝓞 K)))) x =
      g x * idealSummatory K w x - ∫ t in Set.Ioc 1 x, deriv g t * idealSummatory K w t :=
  summatory_mul_eq_sub_integral_mul_of_le _
    one_le_absNorm_real_of_nonZeroDivisors w x hg_diff hg_int

/-- An imaginary norm-power twist preserves a positive power bound for partial sums over the
nonzero ideals of a number field. -/
theorem norm_idealSummatory_mul_cpow_le_of_summatory_le
    (w : (Ideal (𝓞 K))⁰ → ℂ) {C θ x : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ)
    (z : ℂ) (hz : z.re = 0)
    (hC : ∀ t ∈ Set.Icc 1 x, ‖idealSummatory K w t‖ ≤ C * t ^ θ) :
    ‖idealSummatory K
      (fun I ↦ w I * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-z)) x‖ ≤
        C * (1 + ‖z‖ / θ) * x ^ θ := by
  simpa only [idealSummatory] using
    norm_summatory_mul_cpow_le_of_summatory_le
      (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))
      one_le_absNorm_real_of_nonZeroDivisors w hx hθ z hz hC

/-- Abel summation over the height-one primes of `𝓞 K`, from the cutoff `2`. -/
theorem primeSummatory_mul_eq_sub_integral_mul (w : HeightOneSpectrum (𝓞 K) → ℝ) {g : ℝ → ℝ}
    (x : ℝ) (hg_diff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ g t)
    (hg_int : IntegrableOn (deriv g) (Set.Icc 2 x)) :
    primeSummatory K (fun v ↦ w v * g (Ideal.absNorm v.asIdeal)) x =
      g x * primeSummatory K w x - ∫ t in Set.Ioc 2 x, deriv g t * primeSummatory K w t :=
  summatory_mul_eq_sub_integral_mul_of_le _ two_le_absNorm_asIdeal_real w x
    hg_diff hg_int

/-- **Abel summation against `1 / log`.**  For a weight `w` on the height-one primes with
summatory function `A = primeSummatory K w`,
`∑_{N𝔭 ≤ x} w(𝔭) / log N𝔭 = A(x) / log x + ∫_2^x A(t) / (t log² t) dt`.
The identity holds for every real cutoff; below `2` all three terms vanish. -/
theorem primeSummatory_div_log_eq_div_log_add_integral (w : HeightOneSpectrum (𝓞 K) → ℝ)
    (x : ℝ) :
    primeSummatory K (fun v ↦ w v / Real.log (Ideal.absNorm v.asIdeal : ℝ)) x =
      primeSummatory K w x / Real.log x +
        ∫ t in Set.Ioc 2 x, primeSummatory K w t / (t * Real.log t ^ 2) := by
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ ↦ (Real.log u)⁻¹) t :=
    fun t ht ↦ Real.differentiableAt_inv_log (by linarith [ht.1] : (0 : ℝ) < t).ne'
      (by linarith [ht.1] : (1 : ℝ) < t).ne' (by linarith [ht.1] : (-1 : ℝ) < t).ne'
  have hint : IntegrableOn (deriv fun u : ℝ ↦ (Real.log u)⁻¹) (Set.Icc (2 : ℝ) x) := by
    simp only [Real.deriv_inv_log, neg_div]
    exact ((Real.continuousOn_inv_div_log_pow 2).neg.mono fun t (ht : t ∈ Set.Icc 2 x) ↦
      one_lt_two.trans_le ht.1).integrableOn_Icc
  have key := primeSummatory_mul_eq_sub_integral_mul K w x hdiff hint
  have hI : ∫ t in Set.Ioc (2 : ℝ) x, deriv (fun u : ℝ ↦ (Real.log u)⁻¹) t * primeSummatory K w t =
      -∫ t in Set.Ioc (2 : ℝ) x, primeSummatory K w t / (t * Real.log t ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    rw [Real.deriv_inv_log_apply]
    field_simp
  simp only [div_eq_mul_inv] at key hI ⊢
  rw [key, hI]
  ring

variable {K}

private theorem primeTheta_eq_primeSummatory (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeTheta K S x =
      primeSummatory K (S.indicator fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ)) x := by
  rw [primeTheta_apply, primeSummatory_apply]

private theorem primeCount_eq_primeSummatory (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeCount K S x = primeSummatory K (S.indicator 1) x := by
  rw [primeCount_apply, primeSummatory_apply]

/-- **Chebyshev's `ϑ` from `π`.**  The logarithmically weighted prime count is recovered from the
unweighted one by Abel summation, with the inclusive cutoff `N𝔭 ≤ x` and the half-open
integration range `Set.Ioc 2 x`. -/
theorem primeTheta_eq_log_mul_primeCount_sub_integral (S : Set (HeightOneSpectrum (𝓞 K)))
    (x : ℝ) :
    primeTheta K S x =
      Real.log x * primeCount K S x - ∫ t in Set.Ioc 2 x, primeCount K S t / t := by
  have hw : (fun v : HeightOneSpectrum (𝓞 K) ↦ S.indicator (1 : HeightOneSpectrum (𝓞 K) → ℝ) v *
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      S.indicator fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    funext v
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ Real.log t := fun t ht ↦
    Real.differentiableAt_log (by linarith [ht.1] : (0 : ℝ) < t).ne'
  have hint : IntegrableOn (deriv Real.log) (Set.Icc (2 : ℝ) x) := by
    rw [Real.deriv_log']
    refine ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono fun t ht ↦ ?_)
    simpa using (by linarith [ht.1] : (0 : ℝ) < t).ne'
  have key : primeTheta K S x = Real.log x * primeCount K S x -
      ∫ t in Set.Ioc (2 : ℝ) x, deriv Real.log t * primeCount K S t := by
    simp only [primeTheta_eq_primeSummatory, primeCount_eq_primeSummatory]
    rw [← hw]
    exact primeSummatory_mul_eq_sub_integral_mul K _ x hdiff hint
  have hI : ∫ t in Set.Ioc (2 : ℝ) x, deriv Real.log t * primeCount K S t =
      ∫ t in Set.Ioc (2 : ℝ) x, primeCount K S t / t :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [Real.deriv_log, inv_mul_eq_div]
  rw [key, hI]

/-- **Chebyshev's `π` from `ϑ`.**  The unweighted prime count is recovered from the logarithmically
weighted one by Abel summation.  This is the finite identity whose two terms
`TauCeti/NumberTheory/ArithmeticDirichletSeries/Transfer.lean` estimates in order to turn
`ϑ(x) ∼ δx` into `π(x) ∼ δ Li(x)`. -/
theorem primeCount_eq_primeTheta_div_log_add_integral (S : Set (HeightOneSpectrum (𝓞 K)))
    (x : ℝ) :
    primeCount K S x = primeTheta K S x / Real.log x +
      ∫ t in Set.Ioc 2 x, primeTheta K S t / (t * Real.log t ^ 2) := by
  have hw : (fun v : HeightOneSpectrum (𝓞 K) ↦
      S.indicator (fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ)) v /
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      S.indicator (1 : HeightOneSpectrum (𝓞 K) → ℝ) := by
    funext v
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Pi.one_apply,
        div_self (log_absNorm_asIdeal_pos v).ne']
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_div]
  simp only [primeCount_eq_primeSummatory, primeTheta_eq_primeSummatory]
  rw [← hw]
  exact primeSummatory_div_log_eq_div_log_add_integral K _ x

end TauCeti
