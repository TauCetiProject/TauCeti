/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Asymptotics.Sum.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Order.Filter.Ultrafilter

/-!
# Regularly varying sequences

A real sequence `a` is regularly varying with index `ρ` when its extension `x ↦ a ⌈x⌉₊` to the real
line is. When `a n > 0` for large `n`, this means for the ratios of the sequence itself that
`a (m i) / a (n i) → r ^ ρ` whenever `n i → ∞` and `m i / n i → r`, for every `r > 0`. Examples are
the norming constants `a n`, positive for large `n`, with which normalized sums of independent
identically distributed real random variables converge in distribution to a stable law with index
`α`: they are regularly varying with index `ρ = 1 / α`.

## Main results

* `TauCeti.isRegularlyVarying_natCeil_of_tendsto_div`: an eventually positive sequence whose ratios
  converge in this way is regularly varying. `TauCeti.isRegularlyVarying_natCeil_rpow` is the case
  of the powers `n ^ ρ`.
* `TauCeti.IsRegularlyVarying.natCeil_of_tendsto_div`: if `U` is a measurable regularly varying
  function and `a n / U n → c > 0`, then `a` is regularly varying with the same index.
* `TauCeti.IsRegularlyVarying.tendstoUniformlyOn_natFloor_of_natCeil`: for a regularly varying
  sequence, `a ⌊x t⌋₊ / a ⌊x⌋₊ → t ^ ρ` as `x → ∞`, uniformly for `t ∈ [b, c]`, when `b > 0`.
* `TauCeti.IsRegularlyVarying.tendsto_div_of_natCeil`: the ratios of a regularly varying sequence
  converge in this way, along any filter. The ratio `r = 0` is allowed when the index is positive.
* `TauCeti.IsRegularlyVarying.of_monotone_of_natCeil_comp`: if `a` is regularly varying with index
  `ρ > 0` and `U` is nondecreasing, then regular variation of the sequence `U (a n)` with index `σ`
  implies regular variation of `U` with index `σ / ρ`.
* `TauCeti.IsRegularlyVarying.potter_bound_of_natCeil`: Potter's bounds,
  `a m / a n ≤ C max ((m / n) ^ (ρ + ε)) ((m / n) ^ (ρ - ε))` for all large `m` and `n`, when
  `ε > 0` and `C > 1`.
* `TauCeti.IsRegularlyVarying.eventually_forall_le_mul_rpow_mul_of_natCeil`: their case `m ≥ n`,
  `a m ≤ C (m / n) ^ σ a n` for all large `n`, when `σ > ρ` and `C > 1`.
  `TauCeti.IsRegularlyVarying.eventually_forall_rpow_mul_le_of_natCeil` is the lower bound
  `(m / n) ^ σ a n ≤ C a m`, when `σ < ρ` and `C > 1`.
* `TauCeti.IsRegularlyVarying.exists_pos_eventually_forall_mem_Icc_le_mul_of_natCeil`: for `b > 0`,
  some `C > 0` satisfies `a m ≤ C a n` for all large `n` and all `m` with `b ≤ m / n ≤ c`.
  `TauCeti.IsRegularlyVarying.exists_pos_forall_mem_Icc_le_mul_of_natCeil` gives this for all `n`
  when `a n > 0` for all `n ≠ 0`. `TauCeti.IsRegularlyVarying.exists_pos_forall_mul_le_of_natCeil`
  is the version for `(m + 1) / (n + 1)`, which includes the index `0`.
* `TauCeti.IsRegularlyVarying.exists_forall_abs_div_le_of_natCeil`: Potter's bounds for
  `|a m / a n|` and all `m, n ≥ 1`, when `ε > 0`, with some constant `C > 0`.
* `TauCeti.IsRegularlyVarying.eventually_rpow_le_and_le_rpow_of_natCeil`: `a n` lies between
  `n ^ (ρ - ε)` and `n ^ (ρ + ε)` for all large `n`, when `ε > 0`.
* `TauCeti.IsRegularlyVarying.tendsto_comp_natFloor_div_iff`: against a measurable regularly
  varying normalisation `G`, a sequence satisfies `a n / G n → d` if and only if
  `a ⌊y⌋₊ / G y → d` as `y → ∞` through the reals.
* `TauCeti.IsRegularlyVarying.exists_eventually_le_mul_sum_Ioc_of_natCeil`: if `p n ≥ 0` is at least
  of order `1 / (n a n)` along a residue class, the sum of `p k` over `n < k ≤ K n` is at least of
  order `1 / a n`, for some `K`.
* `TauCeti.IsRegularlyVarying.exists_forall_sum_Icc_rpow_div_le_of_natCeil`: if `β + 1 > ρ`, the sum
  of `n ^ β / a n` over `1 ≤ n ≤ N` is at most of order `N ^ (β + 1) / a N`.
* `TauCeti.IsRegularlyVarying.tendsto_atTop_of_natCeil` and
  `TauCeti.IsRegularlyVarying.summable_inv_of_natCeil`: `a n → ∞` when `ρ > 0`, and `∑ 1 / a n`
  converges when `ρ > 1`. `TauCeti.IsRegularlyVarying.summable_of_natCeil`: `∑ a n` converges when
  `ρ < -1`.
* `TauCeti.IsRegularlyVarying.tendsto_natCast_div_of_natCeil_div` and
  `TauCeti.IsRegularlyVarying.isLittleO_rpow_natCast_div_of_natCeil_div`: for an asymptotic inverse
  `A` of `a`, in the sense that `a ⌈A r⌉₊ ∼ r`, the ratio `r / a n` is compared with powers of
  `A r / n` as `n → ∞`. If `A r / n → s` and `ρ > 0`, then `r / a n → s ^ ρ`. If `A r / n → ∞`, then
  `(A r / n) ^ σ = o(r / a n)` for every `σ < ρ`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §1.9, and
  Theorem 1.5.6 (ii) and (iii) for Potter's bounds.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

variable {ρ : ℝ} {a : ℕ → ℝ}

/-- An eventually positive sequence `a` is regularly varying with index `ρ` if
`a (m j) / a (n j) → x ^ ρ` for every `x > 0` and all sequences of natural numbers with
`n j → ∞` and `m j / n j → x`. -/
theorem isRegularlyVarying_natCeil_of_tendsto_div (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : ∀ x > 0, ∀ m n : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun j ↦ (m j : ℝ) / n j) atTop (𝓝 x) →
        Tendsto (fun j ↦ a (m j) / a (n j)) atTop (𝓝 (x ^ ρ))) :
    IsRegularlyVarying ρ (fun x ↦ a ⌈x⌉₊) where
  eventually_pos := tendsto_nat_ceil_atTop.eventually ha
  tendsto_div x hx := by
    have hratio : Tendsto (fun t : ℝ ↦ (⌈t * x⌉₊ : ℝ) / ⌈t⌉₊) atTop (𝓝 x) := by
      have := (tendsto_nat_ceil_mul_div_atTop hx.le).div (tendsto_nat_ceil_div_atTop (R := ℝ))
        one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Pi.div_apply, div_div_div_cancel_right₀ ht.ne', mul_comm]
    exact tendsto_of_seq_tendsto fun s hs ↦
      h x hx _ _ (tendsto_nat_ceil_atTop.comp hs) (hratio.comp hs)

/-- The sequence of powers `n ^ ρ` is regularly varying with index `ρ`. -/
theorem isRegularlyVarying_natCeil_rpow (ρ : ℝ) :
    IsRegularlyVarying ρ fun x ↦ (⌈x⌉₊ : ℝ) ^ ρ :=
  (isRegularlyVarying_rpow ρ).comp_of_tendsto_div (by fun_prop) one_pos
    tendsto_nat_ceil_div_atTop

/-- If `U` is a measurable function, regularly varying with index `ρ`, and `a n / U n` tends to a
constant `c > 0` along the integers, then the sequence `a` is regularly varying with index `ρ`. -/
theorem IsRegularlyVarying.natCeil_of_tendsto_div {U : ℝ → ℝ} {c : ℝ}
    (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (ha : Tendsto (fun n : ℕ ↦ a n / U n) atTop (𝓝 c)) (hc : 0 < c) :
    IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊ :=
  (h.comp_of_tendsto_div hU one_pos tendsto_nat_ceil_div_atTop).of_tendsto_div
    (ha.comp tendsto_nat_ceil_atTop) hc

/-- **Uniform convergence theorem for a regularly varying sequence.** If `a` is regularly varying
with index `ρ`, then `a ⌊x t⌋₊ / a ⌊x⌋₊` tends to `t ^ ρ` as `x → ∞` through the reals, uniformly
for `t` in the interval `[b, c]`, when `b > 0`. -/
theorem IsRegularlyVarying.tendstoUniformlyOn_natFloor_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {b c : ℝ} (hb : 0 < b) :
    TendstoUniformlyOn (fun x t : ℝ ↦ a ⌊x * t⌋₊ / a ⌊x⌋₊) (fun t ↦ t ^ ρ) atTop
      (Set.Icc b c) := by
  have hfloor : IsRegularlyVarying ρ fun x ↦ a ⌊x⌋₊ := by
    simpa using h.comp_of_tendsto_div (g := fun x ↦ (⌊x⌋₊ : ℝ))
      (measurable_from_nat.comp Nat.measurable_ceil) one_pos tendsto_nat_floor_div_atTop
  exact hfloor.tendstoUniformlyOn (measurable_from_nat.comp Nat.measurable_floor) hb

/-- **Potter's bounds for a regularly varying sequence.** If `a` is regularly varying with index
`ρ`, then for `ε > 0` and `C > 1` there is `N ≥ 1` such that `a n > 0` for `n ≥ N` and
`a m / a n ≤ C max ((m / n) ^ (ρ + ε)) ((m / n) ^ (ρ - ε))` for all `m, n ≥ N`. -/
theorem IsRegularlyVarying.potter_bound_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    {ε C : ℝ} (hε : 0 < ε) (hC : 1 < C) :
    ∃ N : ℕ, 0 < N ∧ (∀ n ≥ N, 0 < a n) ∧ ∀ m n : ℕ, N ≤ m → N ≤ n →
      a m / a n ≤ C * max (((m : ℝ) / n) ^ (ρ + ε)) (((m : ℝ) / n) ^ (ρ - ε)) := by
  obtain ⟨x₀, hx₀, hpos, hU⟩ :=
    h.potter_bound (measurable_from_nat.comp Nat.measurable_ceil) hε hC
  refine ⟨⌈x₀⌉₊, Nat.ceil_pos.2 hx₀, fun n hn ↦ ?_, fun m n hm hn ↦ ?_⟩
  · simpa using hpos n (Nat.ceil_le.1 hn)
  · simpa using hU n m (Nat.ceil_le.1 hn) (Nat.ceil_le.1 hm)

/-- **Potter's bounds for all terms of a regularly varying sequence.** If `a` is regularly varying
with index `ρ`, then for every `ε > 0` some constant `C > 0` satisfies
`|a m / a n| ≤ C max ((m / n) ^ (ρ + ε)) ((m / n) ^ (ρ - ε))` for all `m, n ≥ 1`. Finitely many
terms of `a` may vanish or be negative; the ratio is `0` when `a n = 0`. -/
theorem IsRegularlyVarying.exists_forall_abs_div_le_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
      |a m / a n| ≤ C * max (((m : ℝ) / n) ^ (ρ + ε)) (((m : ℝ) / n) ^ (ρ - ε)) := by
  obtain ⟨C, hC0, hC⟩ := h.potter_bound_of_abs_log_le (measurable_from_nat.comp Nat.measurable_ceil)
    one_pos (fun M ↦ ⟨∑ k ∈ Finset.range (⌈M⌉₊ + 1), |Real.log (a k)|, fun x hx ↦
      Finset.single_le_sum (f := fun k ↦ |Real.log (a k)|) (fun k _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono hx.2)))⟩) hε
  refine ⟨C, hC0, fun m n hm hn ↦ ?_⟩
  simpa using hC n m (Nat.one_le_cast_iff_ne_zero.2 hn) (Nat.one_le_cast_iff_ne_zero.2 hm)

/-- The terms of a sequence that is regularly varying with index `ρ` eventually lie between the
powers of `n` with exponents `ρ - ε` and `ρ + ε`, for every `ε > 0`. -/
theorem IsRegularlyVarying.eventually_rpow_le_and_le_rpow_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (ρ - ε) ≤ a n ∧ a n ≤ (n : ℝ) ^ (ρ + ε) := by
  simpa using tendsto_natCast_atTop_atTop.eventually
    (h.eventually_rpow_le_and_le_rpow (measurable_from_nat.comp Nat.measurable_ceil) hε)

/-- A regularly varying sequence of positive index tends to infinity. -/
theorem IsRegularlyVarying.tendsto_atTop_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    (hρ : 0 < ρ) : Tendsto a atTop atTop := by
  simpa [Function.comp_def] using (h.tendsto_atTop
    (measurable_from_nat.comp Nat.measurable_ceil) hρ).comp tendsto_natCast_atTop_atTop

/-- The inverses of the terms of a regularly varying sequence of index `ρ > 1` are summable. -/
theorem IsRegularlyVarying.summable_inv_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    (hρ : 1 < ρ) : Summable fun n ↦ (a n)⁻¹ := by
  have hε : 0 < (ρ - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n ↦ ((n : ℝ) ^ (ρ - (ρ - 1) / 2))⁻¹)
    (Real.summable_nat_rpow_inv.2 (by linarith)) (.of_bound' ?_)
  filter_upwards [h.eventually_rpow_le_and_le_rpow_of_natCeil hε, eventually_gt_atTop 0]
    with n hn hn0
  have hpow : 0 < (n : ℝ) ^ (ρ - (ρ - 1) / 2) := by positivity
  rw [norm_inv, norm_inv, Real.norm_of_nonneg hpow.le, Real.norm_of_nonneg (hpow.le.trans hn.1)]
  exact inv_anti₀ hpow hn.1

/-- A regularly varying sequence with index `ρ < -1` is summable. -/
theorem IsRegularlyVarying.summable_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    (hρ : ρ < -1) : Summable a := by
  simpa using h.inv.summable_inv_of_natCeil (a := fun n ↦ (a n)⁻¹) (by linarith)

/-- The case `r = 0` of `TauCeti.IsRegularlyVarying.tendsto_div_of_natCeil`, by Potter's bounds. -/
private theorem IsRegularlyVarying.tendsto_div_of_natCeil_of_zero
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ) {ι : Type*} {l : Filter ι}
    {m n : ι → ℕ} (hn : Tendsto n l atTop) (hmn : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 0)) :
    Tendsto (fun i ↦ a (m i) / a (n i)) l (𝓝 0) := by
  have ha := h.tendsto_atTop_of_natCeil hρ
  obtain ⟨C, hC0, hC⟩ := h.exists_forall_abs_div_le_of_natCeil (half_pos hρ)
  have hlim : Tendsto (fun i ↦ C * max (((m i : ℝ) / n i) ^ (ρ + ρ / 2))
      (((m i : ℝ) / n i) ^ (ρ - ρ / 2)) + |a 0 / a (n i)|) l (𝓝 0) := by
    simpa using (((hmn.rpow_const_nhds_zero (by linarith)).max
      (hmn.rpow_const_nhds_zero (by linarith))).const_mul C).add
        ((ha.comp hn).const_div_atTop (a 0)).abs
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hn.eventually_ne_atTop 0] with i hi
  rw [Real.norm_eq_abs]
  rcases eq_or_ne (m i) 0 with hm | hm
  · rw [hm]
    exact le_add_of_nonneg_left (by positivity)
  · exact le_add_of_le_of_nonneg (hC _ _ hm hi) (abs_nonneg _)

/-- **Ratios of a regularly varying sequence.** If `a` is regularly varying with index `ρ`, then
`a (m i) / a (n i) → r ^ ρ` along any filter on which `n i → ∞` and `m i / n i → r`, provided that
`r ≠ 0` or `ρ > 0`. -/
theorem IsRegularlyVarying.tendsto_div_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {r : ℝ}
    (hr : r ≠ 0 ∨ 0 < ρ) {ι : Type*} {l : Filter ι} {m n : ι → ℕ} (hn : Tendsto n l atTop)
    (hmn : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 r)) :
    Tendsto (fun i ↦ a (m i) / a (n i)) l (𝓝 (r ^ ρ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rcases (ge_of_tendsto' hmn fun i ↦ by positivity).eq_or_lt with rfl | hr'
  · have hρ : 0 < ρ := hr.resolve_left (not_not.2 rfl)
    rw [Real.zero_rpow hρ.ne']
    exact h.tendsto_div_of_natCeil_of_zero hρ hn hmn
  · -- The case `r > 0`, by the uniform convergence theorem.
    simpa using h.tendsto_comp_div_of_tendsto_div
      ⟨0, (measurable_from_nat.comp Nat.measurable_ceil).comp measurable_subtypeVal⟩ hr'
      (tendsto_natCast_atTop_atTop.comp hn) hmn

/-- Let `a` be regularly varying with index `ρ > 0`, let `U` be nondecreasing, and let `U (a n)` be
regularly varying with index `σ`. Then `U (t x) / U t < b` for large `t` when `b > x ^ (σ / ρ)`. -/
private theorem IsRegularlyVarying.eventually_div_lt_of_natCeil_comp {σ : ℝ} {U : ℝ → ℝ}
    (ha : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ) (hU : Monotone U)
    (h : IsRegularlyVarying σ fun x ↦ U (a ⌈x⌉₊)) {x b : ℝ} (hx : 0 < x) (hb : x ^ (σ / ρ) < b) :
    ∀ᶠ t in atTop, U (t * x) / U t < b := by
  have hatop : Tendsto a atTop atTop := ha.tendsto_atTop_of_natCeil hρ
  -- some `r > 0` satisfies `x < r ^ ρ` and `r ^ σ < b`
  obtain ⟨r, ⟨hr0, hrb⟩, hxr⟩ : ∃ r : ℝ, (0 < r ∧ r ^ σ < b) ∧ x ^ ρ⁻¹ < r := by
    have hx' : 0 < x ^ ρ⁻¹ := Real.rpow_pos_of_pos hx _
    have hcont := (Real.continuousAt_rpow_const (x ^ ρ⁻¹) σ (.inl hx'.ne')).tendsto
    rw [← Real.rpow_mul hx.le, inv_mul_eq_div] at hcont
    exact ((((lt_mem_nhds hx').and (hcont.eventually_lt_const hb)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (x ^ ρ⁻¹)))).exists
  rw [Real.rpow_inv_lt_iff_of_pos hx.le hr0.le hρ] at hxr
  -- `N t` is the first index with `t < a (N t)`
  have hex t : ∃ n, t < a n := (hatop.eventually_gt_atTop t).exists
  let N : ℝ → ℕ := fun t ↦ Nat.find (hex t)
  have hN t : t < a (N t) := Nat.find_spec (hex t)
  have hNtop : Tendsto N atTop atTop := by
    refine Filter.tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [(eventually_all_finset (Finset.range m)).2 fun k _ ↦
      eventually_ge_atTop (a k)] with t ht
    by_contra! hlt
    exact (hN t).not_ge (ht _ (Finset.mem_range.2 hlt))
  have hN1 : Tendsto (fun t ↦ N t - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hNtop
  have hratio : Tendsto (fun t ↦ (⌈r * N t⌉₊ : ℝ) / N t) atTop (𝓝 r) :=
    (tendsto_nat_ceil_mul_div_atTop hr0.le).comp (tendsto_natCast_atTop_atTop.comp hNtop)
  have hratio1 : Tendsto (fun t ↦ (⌈r * N t⌉₊ : ℝ) / (N t - 1 : ℕ)) atTop (𝓝 r) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 0 1 one_ne_zero
    have hmul := hratio.mul (hinv.comp hN1)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hNtop.eventually_gt_atTop 0] with t ht
    rw [Function.comp_apply, Nat.sub_add_cancel ht,
      div_mul_div_cancel₀ (Nat.cast_ne_zero.2 ht.ne')]
  have hUa : ∀ᶠ n in atTop, 0 < U (a n) := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  filter_upwards [(ha.tendsto_div_of_natCeil (.inl hr0.ne') hNtop hratio).eventually_const_lt hxr,
    (h.tendsto_div_of_natCeil (a := fun n ↦ U (a n)) (.inl hr0.ne') hN1 hratio1).eventually_lt_const
      hrb, hNtop.eventually (hatop.eventually_gt_atTop 0), hN1.eventually hUa,
    hNtop.eventually_gt_atTop 0] with t hxt hlt hpos hUt hNt
  have hle : a (N t - 1) ≤ t := not_lt.1 (Nat.find_min (hex t) (Nat.sub_one_lt hNt.ne'))
  rw [lt_div_iff₀ hpos, mul_comm] at hxt
  have hxle : t * x ≤ a ⌈r * N t⌉₊ := (mul_le_mul_of_nonneg_right (hN t).le hx.le).trans hxt.le
  rcases le_or_gt (U (t * x)) 0 with h0 | h0
  · exact (div_nonpos_of_nonpos_of_nonneg h0 (hUt.le.trans (hU hle))).trans_lt
      ((Real.rpow_pos_of_pos hx _).trans hb)
  · exact (div_le_div₀ (h0.le.trans (hU hxle)) (hU hxle) hUt (hU hle)).trans_lt hlt

/-- **Regular variation of a monotone function from values along a sequence.** If `a` is regularly
varying with index `ρ > 0`, `U` is nondecreasing, and `U (a n)` is regularly varying with index `σ`,
then `U` is regularly varying with index `σ / ρ`. -/
theorem IsRegularlyVarying.of_monotone_of_natCeil_comp {σ : ℝ} {U : ℝ → ℝ}
    (ha : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ) (hU : Monotone U)
    (h : IsRegularlyVarying σ fun x ↦ U (a ⌈x⌉₊)) : IsRegularlyVarying (σ / ρ) U := by
  have hpos : ∀ᶠ t in atTop, 0 < U t := by
    obtain ⟨x, hx⟩ := h.eventually_pos.exists
    filter_upwards [eventually_ge_atTop (a ⌈x⌉₊)] with t ht using hx.trans_le (hU ht)
  refine ⟨hpos, fun x hx ↦ tendsto_order.2 ⟨fun c hc ↦ ?_, fun b hb ↦
    ha.eventually_div_lt_of_natCeil_comp hρ hU h hx hb⟩⟩
  have hmul : Tendsto (fun t ↦ t * x) atTop atTop := tendsto_id.atTop_mul_const hx
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards [hpos, hmul.eventually hpos] with t ht htx using hc0.trans_lt (div_pos htx ht)
  -- the lower bound at `t` is the upper bound for `x⁻¹` at `t x`
  have hinv : x⁻¹ ^ (σ / ρ) < c⁻¹ := by
    rw [Real.inv_rpow hx.le]
    exact inv_strictAnti₀ hc0 hc
  filter_upwards [hmul.eventually
    (ha.eventually_div_lt_of_natCeil_comp hρ hU h (inv_pos.2 hx) hinv), hpos,
    hmul.eventually hpos] with t ht hUt hUtx
  rw [mul_inv_cancel_right₀ hx.ne'] at ht
  rw [← inv_div]
  exact (lt_inv_comm₀ hc0 (div_pos hUt hUtx)).2 ht

/-- **Potter's bound for a regularly varying sequence.** If `a` is regularly varying with index `ρ`,
then for `σ > ρ` and `C > 1` the terms after a late index `n` grow at most like a power with
exponent `σ`: `a m ≤ C (m / n) ^ σ a n` for all large `n` and all `m ≥ n`. -/
theorem IsRegularlyVarying.eventually_forall_le_mul_rpow_mul_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {σ C : ℝ} (hσ : ρ < σ) (hC : 1 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, a m ≤ C * ((m : ℝ) / n) ^ σ * a n := by
  obtain ⟨N, hN, hpos, hle⟩ := h.potter_bound_of_natCeil (sub_pos.2 hσ) hC
  filter_upwards [eventually_ge_atTop N] with n hn m hm
  have hmn : 1 ≤ (m : ℝ) / n := (one_le_div (Nat.cast_pos.2 (hN.trans_le hn))).2 (Nat.cast_le.2 hm)
  have := hle m n (hn.trans hm) hn
  rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le hmn (by linarith)), add_sub_cancel] at this
  exact (div_le_iff₀ (hpos n hn)).1 this

/-- **Sequences against a regularly varying normalisation.** If `G` is measurable on a tail
and regularly varying, then `a n / G n → d` as `n → ∞` if and only if `a ⌊y⌋₊ / G y → d` as
`y → ∞` through the reals. -/
theorem IsRegularlyVarying.tendsto_comp_natFloor_div_iff {G : ℝ → ℝ}
    (hGm : ∃ b : ℝ, Measurable fun t : Set.Ici b ↦ G t)
    (hG : IsRegularlyVarying ρ G) {d : ℝ} :
    Tendsto (fun y : ℝ ↦ a ⌊y⌋₊ / G y) atTop (𝓝 d) ↔
      Tendsto (fun n : ℕ ↦ a n / G n) atTop (𝓝 d) := by
  -- `G ⌊y⌋₊ ~ G y`, by the uniform convergence theorem.
  have hequiv : (fun y : ℝ ↦ G ⌊y⌋₊) ~[atTop] G := isEquivalent_of_tendsto_one <| by
    simpa [Pi.div_def] using
      hG.tendsto_comp_div_of_tendsto_div hGm one_pos tendsto_id tendsto_nat_floor_div_atTop
  rw [← tendsto_comp_natFloor_iff (R := ℝ)]
  exact (IsEquivalent.refl.div hequiv).tendsto_nhds_iff.symm

/-- **Potter's lower bound for a regularly varying sequence.** If `a` is regularly varying with
index `ρ`, then for `σ < ρ` and `C > 1` the terms after a late index `n` grow at least like a power
with exponent `σ`: `(m / n) ^ σ a n ≤ C a m` for all large `n` and all `m ≥ n`. -/
theorem IsRegularlyVarying.eventually_forall_rpow_mul_le_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {σ C : ℝ} (hσ : σ < ρ) (hC : 1 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ((m : ℝ) / n) ^ σ * a n ≤ C * a m := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  filter_upwards [IsRegularlyVarying.eventually_forall_le_mul_rpow_mul_of_natCeil (a := fun n ↦
    (a n)⁻¹) h.inv (neg_lt_neg hσ) hC, eventually_forall_ge_atTop.2 hpos, eventually_gt_atTop 0]
    with n hle hpos hn m hm
  have hm0 : 0 < m := hn.trans_le hm
  have han := hpos n le_rfl
  have ham := hpos m hm
  have hle := hle m hm
  rw [Real.rpow_neg (by positivity), mul_assoc, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ ham (by positivity), one_mul] at hle
  exact hle

/-- **A regularly varying sequence is comparable to itself on bounded ratios.** If `a` is regularly
varying, then for `b > 0` there is `C > 0` such that `a m ≤ C a n` for all large `n` and all `m`
with `b ≤ m / n ≤ c`. -/
theorem IsRegularlyVarying.exists_pos_eventually_forall_mem_Icc_le_mul_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {b c : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) / n ∈ Set.Icc b c → a m ≤ C * a n := by
  obtain ⟨C, hC0, hC⟩ := h.exists_pos_eventually_forall_mem_Icc_le_mul
    (measurable_from_nat.comp Nat.measurable_ceil) (b := c) hb
  refine ⟨C, hC0, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hC, eventually_ne_atTop 0]
    with n hn hn0 m hm
  simpa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn0 : (n : ℝ) ≠ 0)] using hn _ hm

/-- **A positive regularly varying sequence is comparable to itself on bounded ratios.** If `a` is
regularly varying and `a n > 0` for `n ≠ 0`, then for `b > 0` there is `C > 0` such that
`a m ≤ C a n` for all `m` and `n` with `b ≤ m / n ≤ c`. -/
theorem IsRegularlyVarying.exists_pos_forall_mem_Icc_le_mul_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (ha : ∀ n, n ≠ 0 → 0 < a n) {b c : ℝ}
    (hb : 0 < b) : ∃ C > 0, ∀ m n : ℕ, (m : ℝ) / n ∈ Set.Icc b c → a m ≤ C * a n := by
  obtain ⟨C, hC0, hC⟩ := h.exists_forall_abs_div_le_of_natCeil one_pos
  have hne (r : ℝ) (hr : r ∈ Set.Icc b c) : r ≠ 0 ∨ 0 ≤ ρ + 1 := .inl (hb.trans_le hr.1).ne'
  have hne' (r : ℝ) (hr : r ∈ Set.Icc b c) : r ≠ 0 ∨ 0 ≤ ρ - 1 := .inl (hb.trans_le hr.1).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun r : ℝ ↦ max (r ^ (ρ + 1)) (r ^ (ρ - 1)))
    (ContinuousOn.sup (continuousOn_id.rpow_const hne) (continuousOn_id.rpow_const hne'))
  refine ⟨max (C * M) 1, lt_max_of_lt_right one_pos, fun m n hmn ↦ ?_⟩
  have hn : n ≠ 0 := by
    rintro rfl
    exact hb.not_ge (by simpa using hmn.1)
  have hm : m ≠ 0 := by
    rintro rfl
    exact hb.not_ge (by simpa using hmn.1)
  have hle := (hC m n hm hn).trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ hmn)) hC0.le)
  have han : 0 < a n := ha n hn
  calc a m = a m / a n * a n := (div_mul_cancel₀ _ han.ne').symm
    _ ≤ |a m / a n| * a n := mul_le_mul_of_nonneg_right (le_abs_self _) han.le
    _ ≤ max (C * M) 1 * a n := mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _)) han.le

/-- **A positive regularly varying sequence at indices of bounded ratio.** If `a` is regularly
varying and `a n > 0` for every `n`, then for every `K` there is `c > 0` such that `c a m ≤ a n` for
all `m` and `n` with `m + 1 ≤ K (n + 1)` and `n + 1 ≤ K (m + 1)`. The index `0` is allowed. -/
theorem IsRegularlyVarying.exists_pos_forall_mul_le_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (ha : ∀ n, 0 < a n) (K : ℕ) :
    ∃ c > 0, ∀ m n : ℕ, m + 1 ≤ K * (n + 1) → n + 1 ≤ K * (m + 1) → c * a m ≤ a n := by
  rcases K.eq_zero_or_pos with rfl | hK
  · exact ⟨1, one_pos, fun m n hm _ ↦ by simp at hm⟩
  obtain ⟨C, hC, hle⟩ := h.exists_pos_forall_mem_Icc_le_mul_of_natCeil (fun n _ ↦ ha n)
    (b := (2 * K : ℝ)⁻¹) (c := 2 * K) (by positivity)
  -- If one of the indices is `0`, the other one is less than `K`.
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : Fin K × Fin K ↦ a p.1 / a p.2
  refine ⟨(max C D)⁻¹, inv_pos.2 (lt_max_of_lt_left hC), fun m n hmn hnm ↦ ?_⟩
  rw [inv_mul_le_iff₀ (lt_max_of_lt_left hC), ← div_le_iff₀ (ha n)]
  rcases m.eq_zero_or_pos with rfl | hm
  · exact (hD (⟨0, hK⟩, ⟨n, by omega⟩)).trans (le_max_right C D)
  rcases n.eq_zero_or_pos with rfl | hn
  · exact (hD (⟨m, by omega⟩, ⟨0, hK⟩)).trans (le_max_right C D)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmn' : (m : ℝ) ≤ 2 * K * n := by exact_mod_cast (by nlinarith : m ≤ 2 * K * n)
  have hnm' : (n : ℝ) ≤ 2 * K * m := by exact_mod_cast (by nlinarith : n ≤ 2 * K * m)
  refine ((div_le_iff₀ (ha n)).2 (hle m n ⟨?_, (div_le_iff₀ hn').2 hmn'⟩)).trans
    (le_max_left C D)
  rwa [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ hm']

/-- **Partial sums of powers against a regularly varying sequence.** Let `a` be regularly varying
with index `ρ`, with `a n > 0` for `n ≥ 1`, and let `β + 1 > ρ`. Then the sum of `n ^ β / a n` over
`1 ≤ n ≤ N` is at most a constant multiple of `N ^ (β + 1) / a N`, for every `N ≥ 1`. -/
theorem IsRegularlyVarying.exists_forall_sum_Icc_rpow_div_le_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (ha : ∀ n, n ≠ 0 → 0 < a n) {β : ℝ}
    (hβ : ρ < β + 1) :
    ∃ K > 0, ∀ N : ℕ, N ≠ 0 →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β / a n ≤ K * ((N : ℝ) ^ (β + 1) / a N) := by
  -- Potter's bound with an exponent `τ > β` leaves a power sum of exponent `β - τ ∈ (-1, 0)`.
  obtain ⟨τ, hmax, hτβ⟩ := exists_between (max_lt hβ (lt_add_one β))
  obtain ⟨hτ, hβτ⟩ := max_lt_iff.1 hmax
  obtain ⟨C, hC0, hC⟩ := h.exists_forall_abs_div_le_of_natCeil (sub_pos.2 hτ)
  refine ⟨C / (β - τ + 1), div_pos hC0 (by linarith), fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have haN := ha N hN
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (n : ℝ) ^ β / a n ≤ C * ((N : ℝ) ^ τ / a N) * (n : ℝ) ^ (β - τ) := fun n hn ↦ by
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have han := ha n (by omega)
    have hle := (le_abs_self _).trans (hC N n hN (by omega))
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div hn0).2 (Nat.cast_le.2 hnN))
      (by linarith)), add_sub_cancel, Real.div_rpow hN0.le hn0.le, div_le_iff₀ han] at hle
    rw [Real.rpow_sub hn0, div_le_iff₀ han]
    calc (n : ℝ) ^ β = (n : ℝ) ^ β / a N * a N := by field_simp
      _ ≤ (n : ℝ) ^ β / a N * (C * ((N : ℝ) ^ τ / (n : ℝ) ^ τ) * a n) := by gcongr
      _ = _ := by ring
  have hpow := sum_range_add_one_rpow_le (α := β - τ) (by linarith) (by linarith) N
  calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β / a n
      ≤ C * ((N : ℝ) ^ τ / a N) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (β - τ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
    _ = C * ((N : ℝ) ^ τ / a N) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ (β - τ) := by
        simp only [Finset.sum_Icc_one_eq_sum_range, Nat.cast_add, Nat.cast_one]
    _ ≤ C * ((N : ℝ) ^ τ / a N) * ((N : ℝ) ^ (β - τ + 1) / (β - τ + 1)) := by gcongr
    _ = C / (β - τ + 1) * ((N : ℝ) ^ (β + 1) / a N) := by
        rw [show (N : ℝ) ^ (β + 1) = (N : ℝ) ^ τ * (N : ℝ) ^ (β - τ + 1) by
          rw [← Real.rpow_add hN0]; congr 1; ring]
        generalize (N : ℝ) ^ (β - τ + 1) = q
        ring

/-- If `n * a n * p n ≥ L > 0` for the large `n` in a residue class, where `a` is regularly varying,
then `p k ≥ c / (n * a n)` for some `c > 0`, for all large `n` and all `k` in the class with
`n ≤ k ≤ K n`. -/
private theorem IsRegularlyVarying.exists_eventually_forall_div_le_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {p : ℕ → ℝ} {m d : ℕ} {L : ℝ} (hL : 0 < L)
    (hlow : ∀ᶠ n in atTop ⊓ 𝓟 {n : ℕ | n ≡ m [MOD d]}, L ≤ n * a n * p n) (K : ℕ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k → k ≤ K * n → k ≡ m [MOD d] →
      c / (n * a n) ≤ p k := by
  obtain ⟨A, _hA0, hA⟩ := h.exists_pos_eventually_forall_mem_Icc_le_mul_of_natCeil (c := K) one_pos
  refine ⟨L / ((K + 1) * A), by positivity, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_inf_principal.1 hlow)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  filter_upwards [hA, eventually_forall_ge_atTop.2 hpos, eventually_ge_atTop N,
    eventually_gt_atTop 0] with n hle hpos hNn hn k hnk hkn hk
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (hn.trans_le hnk)
  have han := hpos n le_rfl
  have hak0 := hpos k hnk
  have hkn' : (k : ℝ) ≤ K * n := by exact_mod_cast hkn
  have hak : a k ≤ A * a n :=
    hle k ⟨(one_le_div hn').2 (Nat.cast_le.2 hnk), (div_le_iff₀ hn').2 hkn'⟩
  have hL' := hN k (hNn.trans hnk) hk
  have hp : 0 < p k := (pos_iff_pos_of_mul_pos (hL.trans_le hL')).1 (by positivity)
  rw [div_div, div_le_iff₀' (by positivity)]
  refine hL'.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  calc (k : ℝ) * a k ≤ k * (A * a n) := by gcongr
    _ ≤ (K + 1) * n * (A * a n) := by gcongr; linarith
    _ = _ := by ring

/-- **Tail sums of a sequence of order `1 / (n a n)`.** Let `a` be regularly varying and let
`p n ≥ 0` satisfy `n * a n * p n ≥ L > 0` for the large `n` in one residue class modulo `d ≠ 0`.
Then the sum of `p k` over `n < k ≤ K n` is at least `c / a n` for large `n`, for some `K` and some
`c > 0`. The index of `a` may have any sign. -/
theorem IsRegularlyVarying.exists_eventually_le_mul_sum_Ioc_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) {m d : ℕ}
    (hd : d ≠ 0) {L : ℝ} (hL : 0 < L)
    (hlow : ∀ᶠ n in atTop ⊓ 𝓟 {n : ℕ | n ≡ m [MOD d]}, L ≤ n * a n * p n) :
    ∃ c > 0, ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, c ≤ a n * ∑ k ∈ Finset.Ioc n (K * n), p k := by
  obtain ⟨c, hc, hle⟩ := h.exists_eventually_forall_div_le_of_natCeil hL hlow (d + 1)
  refine ⟨c, hc, d + 1, ?_⟩
  filter_upwards [hle, tendsto_natCast_atTop_atTop.eventually h.eventually_pos,
    eventually_gt_atTop 0] with n hn han hn0
  rw [Nat.ceil_natCast] at han
  -- Exactly `n` indices of the class lie in `(n, (d + 1) n]`.
  have hcard : {k ∈ Finset.Ioc n ((d + 1) * n) | k ≡ m [MOD d]}.card = n := by
    have hdiv : (((d + 1) * n : ℕ) - m : ℚ) / d = (n - m) / d + n := by
      push_cast
      field_simp
      ring
    have h := Nat.Ioc_filter_modEq_card n ((d + 1) * n) (Nat.pos_of_ne_zero hd) m
    rw [hdiv, Int.floor_add_natCast, add_sub_cancel_left, max_eq_left n.cast_nonneg] at h
    exact_mod_cast h
  calc c = a n * (n • (c / (n * a n))) := by
        rw [nsmul_eq_mul]
        field_simp
    _ ≤ a n * ∑ k ∈ Finset.Ioc n ((d + 1) * n) with k ≡ m [MOD d], p k := by
        gcongr
        refine (congrArg (· • _) hcard.symm).trans_le (Finset.card_nsmul_le_sum _ _ _ fun k hk ↦ ?_)
        obtain ⟨hk, hkm⟩ := Finset.mem_filter.1 hk
        exact hn k (Finset.mem_Ioc.1 hk).1.le (Finset.mem_Ioc.1 hk).2 hkm
    _ ≤ a n * ∑ k ∈ Finset.Ioc n ((d + 1) * n), p k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun k _ _ ↦ hp k) han.le

/-! ### Asymptotic inverses -/

variable {A : ℕ → ℝ}

/-- The case `r → ∞` of `TauCeti.IsRegularlyVarying.tendsto_natCast_div_of_natCeil_div`. -/
private theorem IsRegularlyVarying.tendsto_natCast_div_of_natCeil_div_of_tendsto_atTop
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ)
    (hA : Tendsto (fun r : ℕ ↦ a ⌈A r⌉₊ / r) atTop (𝓝 1)) {ι : Type*} {l : Filter ι} {r n : ι → ℕ}
    (hr : Tendsto r l atTop) (hn : Tendsto n l atTop) {s : ℝ}
    (hs : Tendsto (fun i ↦ A (r i) / n i) l (𝓝 s)) :
    Tendsto (fun i ↦ (r i : ℝ) / a (n i)) l (𝓝 (s ^ ρ)) := by
  have hAr := (hA.tendsto_atTop_of_natCeil_div one_ne_zero).comp hr
  have hceil : Tendsto (fun i ↦ (⌈A (r i)⌉₊ : ℝ) / n i) l (𝓝 s) := by
    have h1 := hs.mul ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp hAr)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hAr.eventually_gt_atTop 0] with i hi
    simp only [Function.comp_apply] at hi ⊢
    field_simp
  have h1 := (h.tendsto_div_of_natCeil (.inr hρ) hn hceil).div (hA.comp hr) one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [(hA.comp hr).eventually_ne one_ne_zero, hr.eventually_gt_atTop 0] with i hi hri
  have hai : a ⌈A (r i)⌉₊ ≠ 0 := fun h0 ↦ by simp [h0] at hi
  have hri' : (r i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

/-- Let `a` be regularly varying with index `ρ > 0` and let `a ⌈A r⌉₊ ∼ r` as `r → ∞`. If `n → ∞`
and `A r / n → s` along a filter, then `r / a n → s ^ ρ`. Here `r` need not tend to infinity: if it
is bounded, then both limits are `0`. -/
theorem IsRegularlyVarying.tendsto_natCast_div_of_natCeil_div
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ)
    (hA : Tendsto (fun r : ℕ ↦ a ⌈A r⌉₊ / r) atTop (𝓝 1)) {ι : Type*} {l : Filter ι} {r n : ι → ℕ}
    (hn : Tendsto n l atTop) {s : ℝ} (hs : Tendsto (fun i ↦ A (r i) / n i) l (𝓝 s)) :
    Tendsto (fun i ↦ (r i : ℝ) / a (n i)) l (𝓝 (s ^ ρ)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  replace hn := hn.mono_left hU
  replace hs := hs.mono_left hU
  -- Along `U`, either `r` tends to infinity or it is constant.
  rcases U.tendsto_cofinite_or_exists_eventually_eq r with hr | ⟨k, hk⟩
  · rw [Nat.cofinite_eq_atTop] at hr
    exact h.tendsto_natCast_div_of_natCeil_div_of_tendsto_atTop hρ hA hr hn hs
  have hlim : Tendsto (fun i ↦ A k / (n i : ℝ)) U (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (A k)
  obtain rfl : s = 0 := tendsto_nhds_unique hs (hlim.congr' (hk.mono fun i hi ↦ by simp [hi]))
  rw [Real.zero_rpow hρ.ne']
  exact (((h.tendsto_atTop_of_natCeil hρ).comp hn).const_div_atTop (k : ℝ)).congr'
    (hk.mono fun i hi ↦ by simp [hi])

/-- Let `a` be regularly varying with index `ρ` and let `a ⌈A r⌉₊ ∼ r` as `r → ∞`. If `n → ∞` and
`A r / n → ∞` along a filter, then `(A r / n) ^ σ = o(r / a n)` for every `σ < ρ`, by Potter's
bound. -/
theorem IsRegularlyVarying.isLittleO_rpow_natCast_div_of_natCeil_div
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {σ : ℝ} (hσ : σ < ρ)
    (hA : Tendsto (fun r : ℕ ↦ a ⌈A r⌉₊ / r) atTop (𝓝 1)) {ι : Type*} {l : Filter ι} {r n : ι → ℕ}
    (hn : Tendsto n l atTop) (hs : Tendsto (fun i ↦ A (r i) / n i) l atTop) :
    (fun i ↦ (A (r i) / n i) ^ σ) =o[l] fun i ↦ (r i : ℝ) / a (n i) := by
  obtain ⟨τ, hστ, hτ⟩ := exists_between hσ
  refine ((isLittleO_rpow_rpow_atTop hστ).comp_tendsto hs).trans_isBigO (.of_bound 8 ?_)
  have hAr : Tendsto (fun i ↦ A (r i)) l atTop := by
    refine (hs.atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.comp hn)).congr' ?_
    filter_upwards [hn.eventually_ne_atTop 0] with i hi
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hi)
  have hr : Tendsto r l atTop := (hAr.mono_right atTop_le_cofinite).of_tendsto_comp (g := A)
    ((comap_cofinite_le _).trans_eq Nat.cofinite_eq_atTop)
  -- Replace `A r` by `⌈A r⌉₊`, and apply Potter's bound to the indices `n ≤ ⌈A r⌉₊`.
  have hceil : Tendsto (fun i ↦ (A (r i) / ⌈A (r i)⌉₊) ^ τ) l (𝓝 1) := by
    simpa using (((tendsto_nat_ceil_div_atTop (R := ℝ)).comp hAr).inv₀ one_ne_zero).rpow_const
      (p := τ) (.inl (by simp))
  filter_upwards [hs.eventually_ge_atTop 1, hn.eventually_gt_atTop 0,
    hn.eventually (h.eventually_forall_rpow_mul_le_of_natCeil hτ one_lt_two),
    (tendsto_natCast_atTop_atTop.comp hn).eventually h.eventually_pos,
    (hA.comp hr).eventually_le_const one_lt_two, hr.eventually_gt_atTop 0,
    hAr.eventually_gt_atTop 0, hceil.eventually_le_const one_lt_two] with i h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Function.comp_apply, Nat.ceil_natCast] at h4 h5 ⊢
  have hni : (0 : ℝ) < n i := Nat.cast_pos.2 h2
  have hnm : n i ≤ ⌈A (r i)⌉₊ := by exact_mod_cast ((one_le_div hni).1 h1).trans (Nat.le_ceil _)
  have hm : (0 : ℝ) < ⌈A (r i)⌉₊ := h7.trans_le (Nat.le_ceil _)
  rw [div_le_iff₀ (Nat.cast_pos.2 h6)] at h5
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_div_assoc,
    le_div_iff₀ h4]
  calc (A (r i) / n i) ^ τ * a (n i)
      = (A (r i) / ⌈A (r i)⌉₊) ^ τ * ((⌈A (r i)⌉₊ / n i : ℝ) ^ τ * a (n i)) := by
        rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
          div_mul_div_cancel₀ hm.ne']
    _ ≤ 2 * (2 * a ⌈A (r i)⌉₊) := by
        have := h3 _ hnm
        gcongr
    _ ≤ 2 * (2 * (2 * r i)) := by gcongr
    _ = 8 * r i := by ring

/-- Recover a bound at scale `U n / n` from a bound on the shifted sequence weighted by
the falling factorial `(n + m)! / n!`. The scale must be eventually positive and bounded
above by `D * U x` on `[x / 2, x]` for large `x`. -/
theorem eventually_norm_le_of_descFactorial {E : Type*} [SeminormedAddGroup E] {a : ℕ → E}
    {C D : ℝ} {U : ℝ → ℝ} {m : ℕ} (hU : ∀ᶠ x in atTop, 0 < U x)
    (hUD : ∀ᶠ x in atTop, ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, U (x * y) ≤ D * U x)
    (h : ∀ᶠ n : ℕ in atTop,
      ((n + m).descFactorial m : ℝ) * ‖a (n + m)‖ ≤ C * ((n : ℝ) ^ m * U n / n)) :
    ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * D * 2 * (U n / n) := by
  rw [← map_add_atTop_eq_nat m, eventually_map]
  have hlim := tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat m)
  filter_upwards [h, hlim.eventually hUD, hlim.eventually hU,
    tendsto_natCast_atTop_atTop.eventually hU, eventually_ge_atTop (m + 1)]
    with n hn hnD hU1 hU0 hnm
  simp only [Function.comp_apply] at hnD hU1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm' : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have hN : ((n + m : ℕ) : ℝ) = n + m := Nat.cast_add n m
  have hUn : U n ≤ D * U (n + m : ℕ) := by
    have h := hnD (n / (n + m)) ⟨(div_le_div_iff₀ two_pos (by positivity)).2 (by linarith),
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
    rwa [hN, mul_div_cancel₀ _ (by positivity : (n : ℝ) + m ≠ 0), ← hN] at h
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (hU0.le.trans hUn) hU1
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans hn)
      (by positivity)
  have hfac : (n : ℝ) ^ m ≤ ((n + m).descFactorial m : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (n + m) m
    exact_mod_cast (Nat.pow_le_pow_left (by omega) m).trans h
  have hp : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  calc (n : ℝ) ^ m * ‖a (n + m)‖ ≤ C * ((n : ℝ) ^ m * U n / n) := by
        refine le_trans ?_ hn
        gcongr
    _ = (n : ℝ) ^ m * (C * (U n * (1 / n))) := by ring
    _ ≤ (n : ℝ) ^ m * (C * (D * U (n + m : ℕ) * (2 / (n + m : ℕ)))) := by
        have h2 : 1 / (n : ℝ) ≤ 2 / (n + m : ℕ) := by
          rw [hN, div_le_div_iff₀ hn0 (by positivity)]
          linarith
        gcongr
    _ = (n : ℝ) ^ m * (C * D * 2 * (U (n + m : ℕ) / (n + m : ℕ))) := by ring

end TauCeti
