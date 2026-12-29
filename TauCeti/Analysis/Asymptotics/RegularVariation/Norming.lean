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

It also records the asymptotics of the *cutoff index* `⌊1 / U y⌋` as `y → ∞`, which inverts a
norming: `a ⌊1 / U y⌋` is asymptotic to `y`.

## Main results

* `TauCeti.IsRegularlyVarying.exists_tendsto_mul_comp`: there is a positive function `a` with
  `t U (a t) → 1` as `t → ∞`, a generalized inverse of `1 / U`.
* `TauCeti.IsRegularlyVarying.tendsto_atTop_of_tendsto_mul`: every norming tends to `∞`.
* `TauCeti.IsRegularlyVarying.tendsto_div_of_tendsto_comp_div`: if `a → ∞` and
  `U b / U a → c > 0`, then `b / a → c ^ (1 / ρ)`.
* `TauCeti.IsRegularlyVarying.isRegularlyVarying_natCeil_of_tendsto_mul`: every norming, more
  generally every `a` with `n U (a n) → c ≠ 0`, is regularly varying with index `-1/ρ`.
  By `TauCeti.IsRegularlyVarying.tendsto_div_of_natCeil`, `a (m i) / a (n i) → r ^ (-1/ρ)` whenever
  `n i → ∞` and `m i / n i → r > 0`.
* `TauCeti.tendsto_natFloor_inv_atTop`, `TauCeti.tendsto_natFloor_inv_mul_self`: if `f → 0` through
  positive values, then `⌊1 / f⌋ → ∞` and `⌊1 / f⌋ f → 1`.
* `TauCeti.IsRegularlyVarying.tendsto_natFloor_inv_comp_const_mul_mul`: if `U → 0` at `∞`, then
  `⌊1 / U (δ x)⌋ U x → δ ^ (-ρ)` for every `δ > 0`.
* `TauCeti.IsRegularlyVarying.tendsto_comp_natFloor_inv_div`: if `a` is a norming, then
  `a ⌊1 / U y⌋ / y → 1`.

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

/-- A nonincreasing regularly varying function is positive everywhere. -/
theorem IsRegularlyVarying.pos_of_antitone (h : IsRegularlyVarying ρ U) (hU : Antitone U) (x : ℝ) :
    0 < U x := by
  obtain ⟨y, hy, hxy⟩ := (h.eventually_pos.and (eventually_ge_atTop x)).exists
  exact hy.trans_le (hU hxy)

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

/-! ### The cutoff index -/

/-- If `f` tends to `0` through positive values, then `⌊1 / f⌋` tends to `∞`. -/
theorem tendsto_natFloor_inv_atTop {f : ι → ℝ} (hf : Tendsto f l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ⌊(f i)⁻¹⌋₊) l atTop :=
  tendsto_nat_floor_atTop.comp hf.inv_tendsto_nhdsGT_zero

/-- If `f` tends to `0` through positive values, then `⌊1 / f⌋ * f` tends to `1`. -/
theorem tendsto_natFloor_inv_mul_self {f : ι → ℝ} (hf : Tendsto f l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ⌊(f i)⁻¹⌋₊ * f i) l (𝓝 1) :=
  ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hf.inv_tendsto_nhdsGT_zero).congr fun i ↦ by
    simp only [Function.comp_apply, Pi.inv_apply, div_inv_eq_mul]

/-- **The cutoff index at a proportional argument.** If `U` is regularly varying with index `ρ` and
tends to `0` at `∞`, then `⌊1 / U (δ x)⌋ * U x → δ ^ (-ρ)` as `x → ∞`, for every `δ > 0`. -/
theorem IsRegularlyVarying.tendsto_natFloor_inv_comp_const_mul_mul (h : IsRegularlyVarying ρ U)
    (hU₀ : Tendsto U atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x ↦ ⌊(U (δ * x))⁻¹⌋₊ * U x) atTop (𝓝 (δ ^ (-ρ))) := by
  have hδx : Tendsto (fun x : ℝ ↦ δ * x) atTop atTop := tendsto_id.const_mul_atTop hδ
  have hlim := (tendsto_natFloor_inv_mul_self
    ((tendsto_nhdsWithin_iff.2 ⟨hU₀, h.eventually_pos⟩).comp hδx)).div (h.tendsto_div δ hδ)
      (Real.rpow_pos_of_pos hδ _).ne'
  rw [one_div, ← Real.rpow_neg hδ.le] at hlim
  refine hlim.congr' ?_
  filter_upwards [h.eventually_pos, hδx.eventually h.eventually_pos] with x hx hx'
  simp only [Pi.div_apply, Function.comp_apply, mul_comm x δ]
  field_simp

/-- **A norming at the cutoff index.** Let `U` be nonincreasing and regularly varying with index
`ρ < 0`, and let `n * U (a n) → 1`. Then `a ⌊1 / U y⌋ / y → 1` as `y → ∞`. -/
theorem IsRegularlyVarying.tendsto_comp_natFloor_inv_div (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) (hρ : ρ < 0) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * U (a n)) atTop (𝓝 1)) :
    Tendsto (fun y ↦ a ⌊(U y)⁻¹⌋₊ / y) atTop (𝓝 1) := by
  have hU₀ : Tendsto U atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.tendsto_nhds_zero hU.measurable hρ, h.eventually_pos⟩
  have hN := tendsto_natFloor_inv_atTop hU₀
  -- The values of `U` at `a N` and at `y` are both asymptotic to `1 / N`.
  have hlim := (ha.comp hN).div (tendsto_natFloor_inv_mul_self hU₀) one_ne_zero
  rw [div_one] at hlim
  simpa only [Real.one_rpow, id_eq] using h.tendsto_div_of_tendsto_comp_div hU hρ one_pos
    tendsto_id (hlim.congr' (by
      filter_upwards [hN.eventually_ne_atTop 0] with y hy
      exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hy)))

end TauCeti
