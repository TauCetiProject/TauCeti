/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence

/-!
# Norming sequences of nonincreasing regularly varying functions

Let `U` be nonincreasing and regularly varying with index `ρ < 0`, for instance the tail
`U x = F((x, ∞))` of a heavy-tailed law. A *norming* of `U` is a sequence `a` with `n U (a n) → 1`;
for a tail, `a n` is the order of magnitude of the largest of `n` independent samples. This file
proves that normings exist, tend to `∞`, and are regularly varying with index `-1/ρ`.

## Main results

* `TauCeti.IsRegularlyVarying.exists_tendsto_mul_comp`: there is a positive function `a` with
  `t U (a t) → 1` as `t → ∞`, a generalized inverse of `1 / U`.
* `TauCeti.IsRegularlyVarying.tendsto_atTop_of_tendsto_mul`: every norming tends to `∞`.
* `TauCeti.IsRegularlyVarying.tendsto_div_of_tendsto_comp_div`: if `a → ∞` and
  `U b / U a → c > 0`, then `b / a → c ^ (1 / ρ)`.
* `TauCeti.IsRegularlyVarying.tendsto_div_of_tendsto_mul`: if `r → ∞`, `r U a → c > 0` and
  `r U b → θ > 0`, then `b / a → (θ / c) ^ (1 / ρ)`.
* `TauCeti.IsRegularlyVarying.isRegularlyVarying_natCeil_of_tendsto_mul`: every norming, more
  generally every `a` with `n U (a n) → c ≠ 0`, is regularly varying with index `-1/ρ`.
  By `TauCeti.IsRegularlyVarying.tendsto_div_of_natCeil`, `a (m i) / a (n i) → r ^ (-1/ρ)` whenever
  `n i → ∞` and `m i / n i → r > 0`.
* `TauCeti.IsRegularlyVarying.tendsto_natFloor_inv_mul`: if `U → 0`, the integer part of
  `1 / U (c x)` is asymptotic to `c ^ (-ρ) / U x` for every `c > 0`.
* `TauCeti.IsRegularlyVarying.exists_forall_le_mul_natFloor_inv`: a norming with `a n > 0` for every
  `n` inverts `1 / U` up to a constant factor, `y ≤ K a ⌊1 / U y⌋` for every `y`.
* `TauCeti.IsRegularlyVarying.exists_forall_sum_Icc_natFloor_inv_rpow_div_le`: for a norming with
  `a n > 0` for every `n ≥ 1`, if `β + 1 > -1/ρ`, the sum of `n ^ β / a n` over `1 ≤ n ≤ 1 / U y` is
  at most of order `(1 / U y) ^ (β + 1) / y`, for `y > 0`.
* `TauCeti.exists_tendsto_atTop_tendsto_mul_nhds_one`: a sequence `B → ∞` with consecutive ratio
  `B (n + 1) / B n → 1` can be inverted along any `u j → 0`; `B` need not be a norming of some
  regularly varying `U`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §1.5.7.
* S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer, 2007,
  §2.2.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ρ : ℝ} {U : ℝ → ℝ} {ι : Type*} {l : Filter ι}

/-- If `U` is nonincreasing and regularly varying and `U (a i) → 0`, then `a i → ∞`. -/
theorem IsRegularlyVarying.tendsto_atTop_of_tendsto_comp_nhds_zero (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) {a : ι → ℝ} (ha : Tendsto (fun i ↦ U (a i)) l (𝓝 0)) : Tendsto a l atTop := by
  refine Filter.tendsto_atTop.2 fun M ↦ ?_
  filter_upwards [ha.eventually_lt_const (h.pos_of_antitone hU M)] with i hi
  exact (hU.reflect_lt hi).le

/-- Every norming of a nonincreasing regularly varying function tends to `∞`: if `r i → ∞` and
`r i * U (a i)` converges, then `a i → ∞`. -/
theorem IsRegularlyVarying.tendsto_atTop_of_tendsto_mul (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) {r a : ι → ℝ} {c : ℝ} (hr : Tendsto r l atTop)
    (ha : Tendsto (fun i ↦ r i * U (a i)) l (𝓝 c)) : Tendsto a l atTop := by
  refine h.tendsto_atTop_of_tendsto_comp_nhds_zero hU ?_
  have := ha.mul hr.inv_tendsto_atTop
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with i hi
  simp only [Pi.inv_apply]
  field_simp

/-- **Ratios of arguments from ratios of values.** Let `U` be nonincreasing and regularly varying
with index `ρ < 0`. If `a i → ∞` and `U (b i) / U (a i) → c > 0`, then `b i / a i → c ^ (1 / ρ)`. -/
theorem IsRegularlyVarying.tendsto_div_of_tendsto_comp_div (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) (hρ : ρ < 0) {a b : ι → ℝ} {c : ℝ} (hc : 0 < c) (ha : Tendsto a l atTop)
    (hab : Tendsto (fun i ↦ U (b i) / U (a i)) l (𝓝 c)) :
    Tendsto (fun i ↦ b i / a i) l (𝓝 (c ^ ρ⁻¹)) := by
  have hL : 0 < c ^ ρ⁻¹ := Real.rpow_pos_of_pos hc _
  have hLc : (c ^ ρ⁻¹) ^ ρ = c := Real.rpow_inv_rpow hc.le hρ.ne
  have hpos := h.pos_of_antitone hU
  refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · -- Replace `u` by a positive `w`; then `U (b i) < U (a i * w)`, so `a i * w < b i`.
    obtain ⟨w, hw, hwL⟩ := exists_between (max_lt hu hL)
    obtain ⟨huw, hw0⟩ := max_lt_iff.1 hw
    have hcw : c < w ^ ρ := by
      rw [← hLc]
      exact Real.rpow_lt_rpow_of_neg hw0 hwL hρ
    filter_upwards [hab.eventually_lt ((h.tendsto_div w hw0).comp ha) hcw,
      ha.eventually_gt_atTop 0] with i hi hai
    have := hU.reflect_lt ((div_lt_div_iff_of_pos_right (hpos _)).1 hi)
    exact huw.trans ((lt_div_iff₀ hai).2 (by rwa [mul_comm]))
  · have hcv : v ^ ρ < c := by
      rw [← hLc]
      exact Real.rpow_lt_rpow_of_neg hL hv hρ
    filter_upwards [((h.tendsto_div v (hL.trans hv)).comp ha).eventually_lt hab hcv,
      ha.eventually_gt_atTop 0] with i hi hai
    have := hU.reflect_lt ((div_lt_div_iff_of_pos_right (hpos _)).1 hi)
    exact (div_lt_iff₀ hai).2 (by rwa [mul_comm])

/-- **Arguments at a common scale.** Let `U` be nonincreasing and regularly varying with index
`ρ < 0`, and let `r i → ∞`. If `r i * U (a i) → c > 0` and `r i * U (b i) → θ > 0`, then
`b i / a i → (θ / c) ^ (1 / ρ)`. For a norming sequence `a'` and indices `N i → ∞`, this applies
with `r i = N i` and `a i = a' (N i)`. -/
theorem IsRegularlyVarying.tendsto_div_of_tendsto_mul (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) (hρ : ρ < 0) {r a b : ι → ℝ} {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hr : Tendsto r l atTop) (ha : Tendsto (fun i ↦ r i * U (a i)) l (𝓝 c))
    (hb : Tendsto (fun i ↦ r i * U (b i)) l (𝓝 θ)) :
    Tendsto (fun i ↦ b i / a i) l (𝓝 ((θ / c) ^ ρ⁻¹)) := by
  refine h.tendsto_div_of_tendsto_comp_div hU hρ (div_pos hθ hc)
    (h.tendsto_atTop_of_tendsto_mul hU hr ha) ((hb.div ha hc.ne').congr' ?_)
  filter_upwards [hr.eventually_ne_atTop 0] with i hi
  exact mul_div_mul_left _ _ hi

/-- The generalized inverse of `1 / U`: a function `q → ∞` such that `U` exceeds `1 / t` just below
`q t` and is at most `1 / t` just above it. -/
private theorem IsRegularlyVarying.exists_generalizedInverse (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) (hzero : Tendsto U atTop (𝓝 0)) :
    ∃ q : ℝ → ℝ, Tendsto q atTop atTop ∧
      (∀ t w, 0 < q t → 0 < w → w < 1 → t⁻¹ < U (q t * w)) ∧
      ∀ t v, 0 < t → 0 < q t → 1 < v → U (q t * v) ≤ t⁻¹ := by
  let S (t : ℝ) : Set ℝ := {y | 0 ≤ y ∧ U y ≤ t⁻¹}
  have hne {t : ℝ} (ht : 0 < t) : (S t).Nonempty :=
    ((eventually_ge_atTop 0).and (hzero.eventually_le_const (inv_pos.2 ht))).exists
  have hbdd (t : ℝ) : BddBelow (S t) := ⟨0, fun _ hy ↦ hy.1⟩
  refine ⟨fun t ↦ sInf (S t), Filter.tendsto_atTop.2 fun M ↦ ?_, fun t w hqt hw0 hw ↦ ?_,
    fun t v ht hqt hv ↦ ?_⟩
  · filter_upwards [tendsto_inv_atTop_zero.eventually_lt_const (h.pos_of_antitone hU M),
      eventually_gt_atTop 0] with t ht ht0
    exact le_csInf (hne ht0) fun y hy ↦ (hU.reflect_lt (hy.2.trans_lt ht)).le
  · by_contra! hle
    exact (mul_lt_of_lt_one_right hqt hw).not_ge (csInf_le (hbdd t) ⟨by positivity, hle⟩)
  · obtain ⟨y, hy, hyv⟩ := exists_lt_of_csInf_lt (hne ht) (lt_mul_of_one_lt_right hqt hv)
    exact (hU hyv.le).trans hy.2

/-- **Existence of normings.** If `U` is nonincreasing and regularly varying with index `ρ < 0`,
there is a positive function `a` with `t * U (a t) → 1` as `t → ∞`. Restricting `a` to the natural
numbers gives a norming sequence. -/
theorem IsRegularlyVarying.exists_tendsto_mul_comp (h : IsRegularlyVarying ρ U) (hU : Antitone U)
    (hρ : ρ < 0) :
    ∃ a : ℝ → ℝ, (∀ t, 0 < a t) ∧ Tendsto (fun t ↦ t * U (a t)) atTop (𝓝 1) := by
  have hpos := h.pos_of_antitone hU
  obtain ⟨q, hq, hbelow, habove⟩ :=
    h.exists_generalizedInverse hU (h.tendsto_nhds_zero hU.measurable hρ)
  have hcont : Tendsto (fun x : ℝ ↦ (x ^ ρ)⁻¹) (𝓝 1) (𝓝 1) := by
    simpa [Pi.inv_def] using
      ((Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).inv₀ (by simp)).tendsto
  have hratio {w : ℝ} (hw : 0 < w) :
      Tendsto (fun t ↦ U (q t) / U (q t * w)) atTop (𝓝 (w ^ ρ)⁻¹) := by
    simpa [Function.comp_def] using
      ((h.tendsto_div w hw).comp hq).inv₀ (Real.rpow_pos_of_pos hw ρ).ne'
  -- `t * U (q t)` is squeezed between `U (q t) / U (q t * w)` for `w < 1` and for `w > 1`.
  have hlim : Tendsto (fun t ↦ t * U (q t)) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨w, ⟨hwu, hw0⟩, hw1⟩ := ((((hcont.eventually_const_lt hu).and
        (eventually_gt_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Iio 1))).exists
      filter_upwards [(hratio hw0).eventually_const_lt hwu, hq.eventually_gt_atTop 0,
        eventually_gt_atTop 0] with t ht hqt ht0
      refine ht.trans ((div_lt_iff₀ (hpos _)).2 ?_)
      have := (inv_lt_iff_one_lt_mul₀' ht0).1 (hbelow t w hqt hw0 hw1)
      nlinarith [hpos (q t)]
    · obtain ⟨w, ⟨hwv, hw0⟩, hw1⟩ := ((((hcont.eventually_lt_const hv).and
        (eventually_gt_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi 1))).exists
      filter_upwards [(hratio hw0).eventually_lt_const hwv, hq.eventually_gt_atTop 0,
        eventually_gt_atTop 0] with t ht hqt ht0
      refine lt_of_le_of_lt ((le_div_iff₀ (hpos _)).2 ?_) ht
      have := habove t w ht0 hqt hw1
      rw [← one_div, le_div_iff₀ ht0] at this
      nlinarith [hpos (q t)]
  refine ⟨fun t ↦ if 0 < q t then q t else 1, fun t ↦ ?_, hlim.congr' ?_⟩
  · beta_reduce
    split_ifs <;> positivity
  · filter_upwards [hq.eventually_gt_atTop 0] with t ht
    rw [ite_eq_left ht]

/-- **Normings are regularly varying.** Let `U` be nonincreasing and regularly varying with index
`ρ < 0`. Every sequence `a` with `n * U (a n) → c ≠ 0` is regularly varying with index `-1/ρ`. -/
theorem IsRegularlyVarying.isRegularlyVarying_natCeil_of_tendsto_mul
    (h : IsRegularlyVarying ρ U) (hU : Antitone U) (hρ : ρ < 0) {a : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (ha : Tendsto (fun n : ℕ ↦ n * U (a n)) atTop (𝓝 c)) :
    IsRegularlyVarying (-ρ⁻¹) fun x ↦ a ⌈x⌉₊ := by
  have hatop := h.tendsto_atTop_of_tendsto_mul hU tendsto_natCast_atTop_atTop ha
  refine isRegularlyVarying_natCeil_of_tendsto_div (hatop.eventually_gt_atTop 0)
    fun x hx m n hn hmn ↦ ?_
  have hm : Tendsto m atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 ((hmn.pos_mul_atTop hx
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)).congr' ?_)
    filter_upwards [hn.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hj.ne')
  have hU' : Tendsto (fun j ↦ U (a (m j)) / U (a (n j))) atTop (𝓝 x⁻¹) := by
    have := ((ha.comp hm).div (ha.comp hn) hc).mul (hmn.inv₀ hx.ne')
    rw [div_self hc, one_mul] at this
    refine this.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with j hnj hmj
    have hn0 : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hnj.ne'
    have hm0 : (m j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hmj.ne'
    have hu0 := (h.pos_of_antitone hU (a (n j))).ne'
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
  rw [Real.rpow_neg hx.le, ← Real.inv_rpow hx.le]
  exact h.tendsto_div_of_tendsto_comp_div hU hρ (inv_pos.2 hx) (hatop.comp hn) hU'

/-- **Integer cutoffs `⌊1 / U (c x)⌋`.** If `U` is regularly varying with index `ρ` and tends to `0`
at `∞`, then `⌊1 / U (c x)⌋ U x → c ^ (-ρ)` for every `c > 0`. -/
theorem IsRegularlyVarying.tendsto_natFloor_inv_mul (h : IsRegularlyVarying ρ U)
    (h0 : Tendsto U atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ (⌊(U (c * x))⁻¹⌋₊ : ℝ) * U x) atTop (𝓝 (c ^ (-ρ))) := by
  have hcx : Tendsto (fun x : ℝ ↦ c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have h1 : Tendsto (fun x ↦ (U (c * x))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      ((tendsto_nhdsWithin_iff.2 ⟨h0, h.eventually_pos⟩).comp hcx)
  have h2 := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp h1).mul
    ((h.tendsto_div c hc).inv₀ (by positivity))
  rw [← Real.rpow_neg hc.le, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [h.eventually_pos, hcx.eventually h.eventually_pos] with x hx hcx'
  have := hcx'.ne'
  simp only [Function.comp_apply, mul_comm x c]
  field_simp

/-- **A norming inverts `1 / U` up to a constant factor.** Let `U` be nonincreasing and regularly
varying with index `ρ < 0`, and let `a` be a positive sequence with `n * U (a n) → c ≠ 0`. Then
`y ≤ K a ⌊1 / U y⌋` for every real `y`, for some `K > 0`. -/
theorem IsRegularlyVarying.exists_forall_le_mul_natFloor_inv (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) (hρ : ρ < 0) {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n) {c : ℝ} (hc : c ≠ 0)
    (ha : Tendsto (fun n : ℕ ↦ n * U (a n)) atTop (𝓝 c)) :
    ∃ K > 0, ∀ y, y ≤ K * a ⌊(U y)⁻¹⌋₊ := by
  have hUpos := h.pos_of_antitone hU
  have hc0 : 0 < c :=
    (ge_of_tendsto' ha fun n ↦ mul_nonneg n.cast_nonneg (hUpos _).le).lt_of_ne' hc
  have hinv : Tendsto (fun y ↦ (U y)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨h.tendsto_nhds_zero hU.measurable hρ,
      .of_forall hUpos⟩).inv_tendsto_nhdsGT_zero
  set N : ℝ → ℕ := fun y ↦ ⌊(U y)⁻¹⌋₊
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp hinv
  have hNU : Tendsto (fun y ↦ N y * U y) atTop (𝓝 1) := by
    simpa using h.tendsto_natFloor_inv_mul (h.tendsto_nhds_zero hU.measurable hρ) one_pos
  have hlim := h.tendsto_div_of_tendsto_mul hU hρ hc0 one_pos
    (tendsto_natCast_atTop_atTop.comp hN) (ha.comp hN) hNU
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (hlim.eventually_le_const (lt_add_one _))
  -- Below `y₀` only the indices up to `N y₀` occur.
  have hL : 0 < (1 / c) ^ ρ⁻¹ + 1 := by positivity
  have hsum : 0 ≤ ∑ k ∈ Finset.range (N y₀ + 1), |y₀| / a k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (hpos k).le
  refine ⟨(1 / c) ^ ρ⁻¹ + 1 + ∑ k ∈ Finset.range (N y₀ + 1), |y₀| / a k, by positivity,
    fun y ↦ ?_⟩
  have haN := hpos (N y)
  rcases le_or_gt y₀ y with hy | hy
  · exact ((div_le_iff₀ haN).1 (hy₀ y hy)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum) haN.le)
  · have hNy : N y ∈ Finset.range (N y₀ + 1) := Finset.mem_range.2 <| Nat.lt_succ_of_le <|
      Nat.floor_mono (inv_anti₀ (hUpos y₀) (hU hy.le))
    calc y ≤ |y₀| / a (N y) * a (N y) := by
          rw [div_mul_cancel₀ _ haN.ne']
          exact hy.le.trans (le_abs_self _)
      _ ≤ _ := by
          gcongr
          exact (Finset.single_le_sum (f := fun k ↦ |y₀| / a k)
            (fun k _ ↦ div_nonneg (abs_nonneg _) (hpos k).le) hNy).trans
              (le_add_of_nonneg_left hL.le)

/-- **Sums over the indices up to `1 / U y`.** Let `U` be nonincreasing and regularly varying with
index `ρ < 0`, let `n * U (a n) → c ≠ 0` with `a n > 0` for `n ≥ 1`, and let `β + 1 > -1/ρ`.
Then the sum of `n ^ β / a n` over `1 ≤ n ≤ 1 / U y` is at most a constant multiple of
`(1 / U y) ^ (β + 1) / y`, for every `y > 0`. -/
theorem IsRegularlyVarying.exists_forall_sum_Icc_natFloor_inv_rpow_div_le
    (h : IsRegularlyVarying ρ U) (hU : Antitone U) (hρ : ρ < 0) {a : ℕ → ℝ}
    (hpos : ∀ n, n ≠ 0 → 0 < a n) {c : ℝ} (hc : c ≠ 0)
    (ha : Tendsto (fun n : ℕ ↦ n * U (a n)) atTop (𝓝 c)) {β : ℝ} (hβ : -ρ⁻¹ < β + 1) :
    ∃ K > 0, ∀ y > 0, ∑ n ∈ Finset.Icc 1 ⌊(U y)⁻¹⌋₊, (n : ℝ) ^ β / a n ≤
      K * ((U y)⁻¹ ^ (β + 1) / y) := by
  have hUpos := h.pos_of_antitone hU
  have hβ0 : 0 < β + 1 := (neg_pos.2 (inv_lt_zero.2 hρ)).trans hβ
  obtain ⟨K, hK0, hK⟩ := (h.isRegularlyVarying_natCeil_of_tendsto_mul hU hρ hc
    ha).exists_forall_sum_Icc_rpow_div_le_of_natCeil hpos hβ
  -- The value `a 0` does not matter; replace it by `1` to invert `1 / U`.
  obtain ⟨L, hL0, hL⟩ := h.exists_forall_le_mul_natFloor_inv hU hρ (a := Function.update a 0 1)
    (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simpa [hn] using hpos n hn) hc
    (ha.congr' <| by
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [Function.update_of_ne hn])
  refine ⟨K * L, by positivity, fun y hy ↦ ?_⟩
  have hUy := hUpos y
  rcases eq_or_ne ⌊(U y)⁻¹⌋₊ 0 with hN | hN
  · rw [hN, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  have haN := hpos _ hN
  have hinv : (a ⌊(U y)⁻¹⌋₊)⁻¹ ≤ L / y := by
    rw [inv_le_comm₀ haN (by positivity), inv_div, div_le_iff₀' hL0]
    simpa [Function.update_of_ne hN] using hL y
  calc _ ≤ K * ((⌊(U y)⁻¹⌋₊ : ℝ) ^ (β + 1) / a ⌊(U y)⁻¹⌋₊) := hK _ hN
    _ ≤ K * ((U y)⁻¹ ^ (β + 1) * (L / y)) := by
        rw [div_eq_mul_inv]
        gcongr
        exact Nat.floor_le (by positivity)
    _ = _ := by ring

/-- If `B → ∞` and `B (n + 1) / B n → 1`, then for every sequence `u j → 0` along a filter `l`
there are indices `nidx j → ∞` along `l` with `B (nidx j) * u j → 1`. -/
theorem exists_tendsto_atTop_tendsto_mul_nhds_one {ι : Type*} {l : Filter ι} {B : ℕ → ℝ}
    (hBtop : Tendsto B atTop atTop)
    (hBratio : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1)) {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] (0 : ℝ))) :
    ∃ nidx : ι → ℕ, Tendsto nidx l atTop ∧
      Tendsto (fun j => B (nidx j) * u j) l (𝓝 1) := by
  classical
  -- Stage 1: replace `u` by a sequence positive at every index, without changing its limit.
  have hu_pos : ∀ᶠ j in l, 0 < u j := hu.eventually self_mem_nhdsWithin
  have hu0 : Tendsto u l (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  let u' : ι → ℝ := fun j => if 0 < u j then u j else 1
  have hu'_eq : ∀ᶠ j in l, u' j = u j := by
    filter_upwards [hu_pos] with j hj; simp [u', hj]
  have hu'_pos : ∀ j, 0 < u' j := by
    intro j; unfold u'; split_ifs with hj
    · exact hj
    · norm_num
  have hu'_tendsto0 : Tendsto u' l (𝓝 0) := hu0.congr' (hu'_eq.mono fun j hj => hj.symm)
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  have hexists : ∀ j : ι, ∃ n : ℕ, 1 ≤ B n * u' j := by
    intro j
    obtain ⟨n, hn⟩ := (hBtop.eventually (eventually_ge_atTop (1 / u' j))).exists
    refine ⟨n, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hn (hu'_pos j).le
    have h1 : (1 / u' j) * u' j = 1 := by field_simp [(hu'_pos j).ne']
    linarith
  -- Stage 2: choose the minimal index `nidx`, and show that it tends to infinity.
  let nidx : ι → ℕ := fun j => Nat.find (hexists j)
  have hspec : ∀ j : ι, 1 ≤ B (nidx j) * u' j := fun j => Nat.find_spec (hexists j)
  have hnidx_tendsto : Tendsto nidx l atTop := by
    rw [tendsto_atTop]; intro N
    have hfin : ∀ᶠ j in l, ∀ i ∈ Finset.range N, B i * u' j < 1 := by
      rw [Filter.eventually_all_finset]
      intro i _
      by_cases hBi : 0 < B i
      · have hsmall := hu'_tendsto0.eventually
          (Iio_mem_nhds (show (0 : ℝ) < 1 / B i by exact div_pos one_pos hBi))
        filter_upwards [hsmall] with j hj
        have h := mul_lt_mul_of_pos_right hj hBi
        have h1 : (1 / B i) * B i = 1 := by field_simp [hBi.ne']
        have h' : u' j * B i < 1 := by rwa [h1] at h
        simpa only [mul_comm] using h'
      · have hBneg : B i ≤ 0 := le_of_not_gt hBi
        filter_upwards with j
        have hprod : B i * u' j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hBneg (hu'_pos j).le
        linarith
    filter_upwards [hfin] with j hj
    by_contra hlt
    push Not at hlt
    exact not_le_of_gt (hj (nidx j) (Finset.mem_range.mpr hlt)) (hspec j)
  -- Stage 3: the ratio along the predecessor `nidx - 1` tends to `1`.
  have hnidx_pred_tendsto : Tendsto (fun j : ι => nidx j - 1) l atTop :=
    (tendsto_sub_atTop_nat 1).comp hnidx_tendsto
  have hBratio_pred : Tendsto (fun j : ι => B (nidx j) / B (nidx j - 1)) l (𝓝 1) := by
    have h := hBratio.comp hnidx_pred_tendsto
    refine h.congr' ?_
    filter_upwards [hnidx_tendsto.eventually_ge_atTop 1] with j hj
    have hsucc : nidx j - 1 + 1 = nidx j := by omega
    simp only [Function.comp_apply, hsucc]
  -- Stage 4: use minimality of `nidx j` to squeeze `B (nidx j) * u' j` by the ratio.
  have hy_le : ∀ᶠ j : ι in l, B (nidx j) * u' j ≤ B (nidx j) / B (nidx j - 1) := by
    have hBcur_ev : ∀ᶠ j : ι in l, 0 < B (nidx j) := hnidx_tendsto.eventually hB
    have hBprev_ev : ∀ᶠ j : ι in l, 0 < B (nidx j - 1) :=
      hnidx_pred_tendsto.eventually hB
    filter_upwards [hnidx_tendsto.eventually_ge_atTop 1, hBcur_ev, hBprev_ev] with j hj hBcur hBprev
    have hlt : nidx j - 1 < nidx j := by omega
    have hnot := Nat.find_min (hexists j) hlt
    have hprod_lt : B (nidx j - 1) * u' j < 1 := lt_of_not_ge hnot
    have hu_lt : u' j < (B (nidx j - 1))⁻¹ := by
      rw [inv_eq_one_div]; exact (lt_div_iff₀ hBprev).2 (by simpa [mul_comm] using hprod_lt)
    have hmul := mul_le_mul_of_nonneg_left hu_lt.le hBcur.le
    simpa only [div_eq_mul_inv] using hmul
  have hu'_lim : Tendsto (fun j : ι => B (nidx j) * u' j) l (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hBratio_pred (Eventually.of_forall hspec) hy_le
  refine ⟨nidx, hnidx_tendsto, hu'_lim.congr' ?_⟩
  filter_upwards [hu'_eq] with j hj
  rw [hj]

end TauCeti
