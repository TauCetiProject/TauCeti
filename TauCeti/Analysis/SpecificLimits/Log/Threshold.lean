/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The limit of `n (1 - p) ^ (n - k)` for `p` near `log n / n`

If each of `n` objects survives with probability `(1 - p) ^ (n - k)`, the mean number of survivors
is `n (1 - p) ^ (n - k)`. This file finds its limit as `n → ∞` for `p` near `log n / n`, where it
passes from `∞` to `0`. With `k = 1` it is the mean number of isolated vertices of a random graph
on `n` vertices with edge probability `p`.

The parameters `n i : ℕ` and `p i : ℝ` run along any filter, and the position of `p` relative to
`log n / n` is measured by `n p - log n`.

## Main results

* `Real.tendsto_natCast_mul_one_sub_pow_nhds_exp_neg`: if `n p - log n → c`, then
  `n (1 - p) ^ (n - k) → exp (-c)`;
* `Real.tendsto_natCast_mul_one_sub_pow_atTop`: if `n p - log n → -∞`, then
  `n (1 - p) ^ (n - k) → ∞`;
* `Real.tendsto_natCast_mul_one_sub_pow_nhds_zero`: if `n p - log n → ∞` and `p ≤ 1`, then
  `n (1 - p) ^ (n - k) → 0`;
* `Real.tendsto_natCast_mul_sq_nhds_zero_of_isBoundedUnder` and
  `Real.tendsto_zero_of_isBoundedUnder_natCast_mul_sub_log`: if `n p - log n` is bounded above and
  `p ≥ 0`, then `n p² → 0` and `p → 0`;
* `Real.eventually_mul_log_le_natCast_mul_of_isBoundedUnder`: if `n → ∞` and `n p - log n` is
  bounded below, then eventually `a log n ≤ n p`, for every `a < 1`;
* `Real.tendsto_atTop_of_tendsto_natCast_mul_sub_log_atBot`: if `n p - log n → -∞` and `p ≥ 0`, then
  `n → ∞`;
* `TauCeti.Real.tendsto_natCast_mul_exp_neg_nhds_exp_neg`: if `n` is eventually positive and
  `n p - log n → c`, then `n exp (-n p) → exp (-c)`, where `n` need not tend to `∞`;
* `TauCeti.Real.isEquivalent_natCast_mul_exp_neg_sub`: if `n → ∞` and `n p - log n → c`, then
  `n exp (-n p)` exceeds `n (1 - p) ^ (n - 1)` by asymptotically `exp (-c) (log n)² / (2 n)`, so the
  two have the same limit but differ by more than `log n / n`;
* `Real.isEquivalent_one_sub_pow_add_sub_one_mul_one_sub_pow`: if `n p - log n → c`, then the
  probability `(1 - p) ^ (n - 1) + (n - 1) p (1 - p) ^ (n - 2)` of at most one success in `n - 1`
  trials is asymptotic to `exp (-c) log n / n`, and
  `Real.isEquivalent_two_mul_one_sub_exp_mul_one_sub_pow_add`: the product of this probability with
  `2 (1 - exp (-n (1 - p) ^ (n - 1)))`, which bounds the distance to a Poisson law of the number of
  isolated vertices of a random graph.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace Real

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {p : ι → ℝ}

/-- If `n → ∞`, `p ≥ 0` and `n p - log n` is bounded above, then `n p² → 0`. -/
theorem tendsto_natCast_mul_sq_nhds_zero_of_isBoundedUnder (hn : Tendsto n l atTop)
    (hp : ∀ᶠ i in l, 0 ≤ p i)
    (h : l.IsBoundedUnder (· ≤ ·) fun i ↦ (n i : ℝ) * p i - log (n i)) :
    Tendsto (fun i ↦ (n i : ℝ) * p i ^ 2) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := h
  rw [eventually_map] at hC
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  -- `n p² = (n p)² / n ≤ 2 (log² n + C²) / n`
  have hlog : Tendsto (fun i ↦ 2 * (log (n i) ^ 2 / n i + C ^ 2 / n i)) l (𝓝 0) := by
    simpa using ((isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp hn').add
      (tendsto_const_nhds.div_atTop hn')).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (.of_forall fun i ↦ by positivity) ?_
  filter_upwards [hC, hp, hn'.eventually_gt_atTop 0] with i hi hpi hni
  rw [← add_div, ← mul_div_assoc, le_div_iff₀ hni]
  have h0 : 0 ≤ (n i : ℝ) * p i := by positivity
  nlinarith [sq_nonneg (log (n i) - C)]

/-- If `n → ∞`, `p ≥ 0` and `n p - log n` is bounded above, then `p → 0`. -/
theorem tendsto_zero_of_isBoundedUnder_natCast_mul_sub_log (hn : Tendsto n l atTop)
    (hp : ∀ᶠ i in l, 0 ≤ p i)
    (h : l.IsBoundedUnder (· ≤ ·) fun i ↦ (n i : ℝ) * p i - log (n i)) :
    Tendsto p l (𝓝 0) := by
  refine tendsto_sq_nhds_zero_iff.1 (squeeze_zero' (.of_forall fun i ↦ sq_nonneg _) ?_
    (tendsto_natCast_mul_sq_nhds_zero_of_isBoundedUnder hn hp h))
  filter_upwards [hn.eventually_ge_atTop 1] with i hi
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hi)

/-- If `p ≥ 0` and `n p - log n → -∞`, then `n → ∞`. -/
theorem tendsto_atTop_of_tendsto_natCast_mul_sub_log_atBot (hp : ∀ᶠ i in l, 0 ≤ p i)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l atBot) : Tendsto n l atTop := by
  refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' l ?_ (tendsto_neg_atBot_atTop.comp h))
  filter_upwards [hp] with i hi
  -- `log n - n p ≤ log n ≤ n`
  have h1 := log_le_self (Nat.cast_nonneg (α := ℝ) (n i))
  have h2 : 0 ≤ (n i : ℝ) * p i := by positivity
  simp only [Function.comp_apply]
  linarith

/-- If `n → ∞` and `n p - log n` is bounded below, then eventually `a log n ≤ n p`, for every
`a < 1`. -/
theorem eventually_mul_log_le_natCast_mul_of_isBoundedUnder {a : ℝ} (ha : a < 1)
    (hn : Tendsto n l atTop) (h : l.IsBoundedUnder (· ≥ ·) fun i ↦ (n i : ℝ) * p i - log (n i)) :
    ∀ᶠ i in l, a * log (n i) ≤ n i * p i := by
  obtain ⟨c, hc⟩ := h.eventually_ge
  filter_upwards [hc, ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop
      (sub_pos.2 ha)).eventually_ge_atTop (-c)] with i hi hlog
  simp only [Function.comp_apply] at hlog
  linarith

/-- If `n → ∞` and `n p - log n` converges, then eventually `p ≥ 0`. -/
private theorem eventually_nonneg_of_tendsto_natCast_mul_sub_log {c : ℝ} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l (𝓝 c)) : ∀ᶠ i in l, 0 ≤ p i := by
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [(h.add_atTop (tendsto_log_atTop.comp hn')).eventually_ge_atTop 0,
    hn'.eventually_gt_atTop 0] with i hi hni
  simp only [Function.comp_apply, sub_add_cancel] at hi
  exact nonneg_of_mul_nonneg_right hi hni

/-- If `n → ∞` and `n p - log n` converges, then `p → 0`. -/
theorem tendsto_zero_of_tendsto_natCast_mul_sub_log {c : ℝ} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l (𝓝 c)) : Tendsto p l (𝓝 0) :=
  tendsto_zero_of_isBoundedUnder_natCast_mul_sub_log hn
    (eventually_nonneg_of_tendsto_natCast_mul_sub_log hn h) h.isBoundedUnder_le

/-- **Inside the window.** If `n → ∞` and `n p - log n → c`, then
`n (1 - p) ^ (n - k) → exp (-c)`, for every fixed `k`. -/
theorem tendsto_natCast_mul_one_sub_pow_nhds_exp_neg {c : ℝ} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l (𝓝 c)) (k : ℕ) :
    Tendsto (fun i ↦ (n i : ℝ) * (1 - p i) ^ (n i - k)) l (𝓝 (exp (-c))) := by
  have hp := tendsto_zero_of_tendsto_natCast_mul_sub_log hn h
  have hsq := tendsto_natCast_mul_sq_nhds_zero_of_isBoundedUnder hn
    (eventually_nonneg_of_tendsto_natCast_mul_sub_log hn h) h.isBoundedUnder_le
  have hsq' : Tendsto (fun i ↦ ((n i - k : ℕ) : ℝ) * p i ^ 2) l (𝓝 0) :=
    squeeze_zero (fun i ↦ by positivity) (fun i ↦ by gcongr; exact Nat.sub_le _ _) hsq
  -- `n (1 - p) ^ (n - k) = (1 - p) ^ (n - k) e^((n - k) p) · e^(-(n p - log n)) · e^(k p)`
  have hlim := (hsq'.one_sub_mul_exp_pow.mul h.neg.rexp).mul (hp.const_mul (k : ℝ)).rexp
  simp only [mul_pow, ← exp_natCast_mul, one_mul, mul_zero, exp_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn.eventually_ge_atTop (k + 1)] with i hi
  have hni : (0 : ℝ) < n i := by exact_mod_cast (Nat.succ_pos k).trans_le hi
  rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, Nat.cast_sub (by omega), mul_comm]
  congr 1
  exact (congrArg exp (by ring)).trans (exp_log hni)

/-- If `n → ∞` and `n p - log n → c`, then `(1 - p) ^ (n - 1) + (n - 1) p (1 - p) ^ (n - 2)`, the
probability of at most one success in `n - 1` independent trials of probability `p`, is asymptotic
to `exp (-c) log n / n`. -/
theorem isEquivalent_one_sub_pow_add_sub_one_mul_one_sub_pow {c : ℝ} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l (𝓝 c)) :
    (fun i ↦ (1 - p i) ^ (n i - 1) + ((n i : ℝ) - 1) * p i * (1 - p i) ^ (n i - 2)) ~[l]
      fun i ↦ exp (-c) * (log (n i) / n i) := by
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlog := tendsto_log_atTop.comp hn'
  have hp := tendsto_zero_of_tendsto_natCast_mul_sub_log hn h
  have h1 := tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hn h 1
  have h2 := tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hn h 2
  refine (isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [hn'.eventually_gt_atTop 1] with i hi
    have := log_pos hi
    positivity
  -- multiplied by `n / log n`, the left side is
  -- `n (1 - p) ^ (n - 1) / log n + (1 + (n p - log n - p) / log n) (n (1 - p) ^ (n - 2))`
  have hlim := ((h1.div_atTop hlog).add
    ((((h.sub hp).div_atTop hlog).const_add 1).mul h2)).div_const (exp (-c))
  simp only [add_zero, one_mul, zero_add, div_self (exp_pos (-c)).ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn'.eventually_gt_atTop 1] with i hi
  have h0 := (log_pos hi).ne'
  have h0' : (n i : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply, Function.comp_apply]
  field_simp
  ring

/-- If `n → ∞` and `n p - log n → c`, then, with `λ = n (1 - p) ^ (n - 1)`, the quantity
`2 (1 - e^(-λ)) ((1 - p) ^ (n - 1) + (n - 1) p (1 - p) ^ (n - 2))` is asymptotic to
`2 (1 - exp (-e^(-c))) e^(-c) log n / n`. It bounds the total variation distance between the number
of isolated vertices of a random graph and a Poisson variable of mean `λ`. -/
theorem isEquivalent_two_mul_one_sub_exp_mul_one_sub_pow_add {c : ℝ} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l (𝓝 c)) :
    (fun i ↦ 2 * (1 - exp (-(n i * (1 - p i) ^ (n i - 1)))) *
        ((1 - p i) ^ (n i - 1) + ((n i : ℝ) - 1) * p i * (1 - p i) ^ (n i - 2))) ~[l]
      fun i ↦ 2 * (1 - exp (-exp (-c))) * (exp (-c) * (log (n i) / n i)) := by
  have hne : 2 * (1 - exp (-exp (-c))) ≠ 0 := by
    have : exp (-exp (-c)) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 (exp_pos _))
    linarith
  exact ((isEquivalent_const_iff_tendsto hne).2
    (((tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hn h 1).neg.rexp.const_sub 1).const_mul 2)).mul
      (isEquivalent_one_sub_pow_add_sub_one_mul_one_sub_pow hn h)

/-- **Below the window.** If `n → ∞` and `n p - log n → -∞`, then `n (1 - p) ^ (n - k) → ∞`, for
every fixed `k`. -/
theorem tendsto_natCast_mul_one_sub_pow_atTop (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l atBot) (k : ℕ) :
    Tendsto (fun i ↦ (n i : ℝ) * (1 - p i) ^ (n i - k)) l atTop := by
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  refine tendsto_atTop.2 fun M ↦ ?_
  -- compare `p` with `q = (log n + c) / n`, for which the limit is `e^(-c) = |M| + 1`
  set c := -log (|M| + 1)
  have hq : Tendsto (fun i ↦ (n i : ℝ) * ((log (n i) + c) / n i) - log (n i)) l (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn'.eventually_gt_atTop 0] with i hi
    field_simp
    ring
  have hlim := tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hn hq k
  rw [neg_neg, exp_log (by positivity)] at hlim
  filter_upwards [hlim.eventually_const_lt ((le_abs_self M).trans_lt (lt_add_one _)),
    h.eventually_le_atBot c, hn'.eventually_gt_atTop 0,
    (tendsto_zero_of_tendsto_natCast_mul_sub_log hn hq).eventually_le_const zero_lt_one]
    with i hi hpi hni hqi
  have hpq : p i ≤ (log (n i) + c) / n i := by rw [le_div_iff₀ hni]; linarith
  refine hi.le.trans ?_
  gcongr

/-- **Above the window.** If `p ≤ 1` and `n p - log n → ∞`, then `n (1 - p) ^ (n - k) → 0`, for
every fixed `k`. These hypotheses force `n → ∞`. -/
theorem tendsto_natCast_mul_one_sub_pow_nhds_zero (hp : ∀ᶠ i in l, p i ≤ 1)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l atTop) (k : ℕ) :
    Tendsto (fun i ↦ (n i : ℝ) * (1 - p i) ^ (n i - k)) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ exp (-((n i : ℝ) * p i - log (n i))) * exp k) l (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h).mul_const (exp k)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hp] with i hi
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 hi) _)
  filter_upwards [hp, h.eventually_gt_atTop (k : ℝ)] with i hi hki
  -- `k < n p - log n ≤ n`
  have hkn : k < n i := by
    have h1 : (n i : ℝ) * p i ≤ n i := mul_le_of_le_one_right (Nat.cast_nonneg _) hi
    have h2 : 0 ≤ log (n i) := log_natCast_nonneg _
    exact_mod_cast (by linarith : (k : ℝ) < n i)
  have hni : (0 : ℝ) < n i := by exact_mod_cast (Nat.zero_le k).trans_lt hkn
  calc (n i : ℝ) * (1 - p i) ^ (n i - k)
      ≤ n i * exp (-p i) ^ (n i - k) := by
        gcongr
        exact one_sub_le_exp_neg _
    _ = exp (-((n i : ℝ) * p i - log (n i))) * exp (k * p i) := by
        rw [← exp_natCast_mul, ← exp_add, Nat.cast_sub hkn.le]
        nth_rw 1 [← exp_log hni]
        rw [← exp_add]
        congr 1
        ring
    _ ≤ exp (-((n i : ℝ) * p i - log (n i))) * exp k := by
        gcongr
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) hi

end Real

namespace TauCeti.Real

open _root_.Real

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {p : ι → ℝ}

/-- If eventually `n > 0`, and `n p - log n → c`, then `n exp (-n p) → exp (-c)`. -/
theorem tendsto_natCast_mul_exp_neg_nhds_exp_neg {c : ℝ} (hn : ∀ᶠ i in l, 0 < n i)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l (𝓝 c)) :
    Tendsto (fun i ↦ (n i : ℝ) * exp (-(n i * p i))) l (𝓝 (exp (-c))) := by
  refine h.neg.rexp.congr' ?_
  filter_upwards [hn] with i hi
  rw [neg_sub, sub_eq_add_neg, exp_add, exp_log (Nat.cast_pos.2 hi)]

/-- The exponent `-(n p + (n - 1) log (1 - p))`, by which `log (n (1 - p) ^ (n - 1))` falls short of
`log (n exp (-n p))`, is asymptotic to `(log n)² / (2 n)` if `n p - log n → c`. -/
private theorem isEquivalent_natCast_mul_neg_log_one_sub_sub_add {c : ℝ} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l (𝓝 c)) :
    (fun i ↦ (n i : ℝ) * (-log (1 - p i) - p i) + log (1 - p i)) ~[l]
      fun i ↦ log (n i) ^ 2 / (2 * n i) := by
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hp := tendsto_zero_of_tendsto_natCast_mul_sub_log hn h
  have hn₀ := hn.eventually_ne_atTop 0
  -- `n p ~ log n`, so `n (-log (1 - p) - p) ~ n p² / 2 ~ (log n)² / (2 n)`
  have hnp : (fun i ↦ (n i : ℝ) * p i) ~[l] fun i ↦ log (n i) :=
    (h.isBigO_one ℝ).trans_isLittleO
      ((isLittleO_const_log_atTop (c := 1)).comp_tendsto hn')
  have hquad : (fun i ↦ (n i : ℝ) * (-log (1 - p i) - p i)) ~[l]
      fun i ↦ log (n i) ^ 2 / (2 * n i) := by
    refine ((IsEquivalent.refl (u := fun i ↦ (n i : ℝ))).mul
      (isEquivalent_neg_log_one_sub_sub.comp_tendsto hp)).trans ?_
    refine ((hnp.pow 2).div (IsEquivalent.refl (u := fun i ↦ 2 * (n i : ℝ)))).congr_left ?_
    filter_upwards [hn₀] with i hi
    simp only [Pi.div_apply, Pi.pow_apply, Pi.mul_apply, Function.comp_apply]
    field_simp
  -- `log (1 - p) = O(p) = O(log n / n)` is of lower order
  have hlin : (fun i ↦ log (1 - p i)) =o[l] fun i ↦ log (n i) ^ 2 / (2 * n i) := by
    have h1 : (fun x : ℝ ↦ log (1 - x)) =O[𝓝 0] fun x ↦ x := by
      have : DifferentiableAt ℝ (fun x : ℝ ↦ log (1 - x)) 0 := by
        refine DifferentiableAt.log (by fun_prop) (by simp)
      simpa using this.isBigO_sub
    have h2 : p =O[l] fun i ↦ log (n i) / n i := by
      refine (hnp.div (IsEquivalent.refl (u := fun i ↦ (n i : ℝ)))).isBigO.congr' ?_ .rfl
      filter_upwards [hn₀] with i hi
      simp only [Pi.div_apply]
      field_simp
    refine ((h1.comp_tendsto hp).trans h2).trans_isLittleO ?_
    refine (isLittleO_log_div_log_sq_div.comp_tendsto hn').trans_isBigO ?_
    refine (isBigO_const_mul_self 2 (fun i ↦ log (n i) ^ 2 / (2 * n i)) l).congr_left fun i ↦ ?_
    simp only [Function.comp_apply]
    field
  exact hquad.add_isLittleO hlin

/-- If `n → ∞` and `n p - log n → c`, then `n exp (-n p)` and `n (1 - p) ^ (n - 1)` both tend to
`exp (-c)`, and their difference is asymptotic to `exp (-c) (log n)² / (2 n)`. -/
theorem isEquivalent_natCast_mul_exp_neg_sub {c : ℝ} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i - log (n i)) l (𝓝 c)) :
    (fun i ↦ n i * exp (-(n i * p i)) - n i * (1 - p i) ^ (n i - 1)) ~[l]
      fun i ↦ exp (-c) * (log (n i) ^ 2 / (2 * n i)) := by
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hexp : Tendsto (fun i ↦ log (n i) ^ 2 / (2 * n i)) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 2 0 2 two_ne_zero).comp hn'
  have hsum := isEquivalent_natCast_mul_neg_log_one_sub_sub_add hn h
  have hone : (fun x : ℝ ↦ 1 - exp (-x)) ~[𝓝 0] fun x ↦ x := by
    have := ((hasDerivAt_neg (0 : ℝ)).exp.const_sub 1).isLittleO
    simpa [IsEquivalent, Pi.sub_def] using this
  have hconst := (isEquivalent_const_iff_tendsto (exp_ne_zero _)).2
    (tendsto_natCast_mul_exp_neg_nhds_exp_neg (hn.eventually_gt_atTop 0) h)
  refine (hconst.mul ((hone.comp_tendsto (hsum.symm.tendsto_nhds hexp)).trans hsum)).congr_left ?_
  filter_upwards [hn.eventually_ne_atTop 0,
    (tendsto_zero_of_tendsto_natCast_mul_sub_log hn h).eventually_lt_const one_pos] with i hi hpi
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hpow : (1 - p i) ^ m = exp (m * log (1 - p i)) := by
    rw [exp_natCast_mul, exp_log (sub_pos.2 hpi)]
  simp only [Pi.mul_apply, Function.comp_apply, hm, Nat.succ_sub_one, hpow]
  rw [mul_sub, mul_one, mul_assoc, ← exp_add]
  congr 3
  push_cast
  ring

end TauCeti.Real
