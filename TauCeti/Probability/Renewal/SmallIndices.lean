/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Probability.Renewal.LargeDeviation

/-!
# Small indices in the renewal sum of a regularly varying tail

Let `F` be a probability measure on `ℝ≥0` whose tail `F((x, ∞))` is regularly varying with index
`-α`, `1/2 < α < 1`. The renewal measure of `F` gives the window `[x, x + h]` the mass
`∑ n, F^{∗n}([x, x + h])`, of the order `1 / (x F((x, ∞)))` for large `x`. This file shows that the
indices `n ≤ 1 / F((δ x, ∞))`, for which the `n`-th arrival time is typically small compared with
`x`, contribute little to this mass when `δ` is small.

This is the estimate that turns a local limit theorem into a strong renewal theorem. No assumption
is made on the local behaviour of `F`, which may be lattice or have atoms; for `α ≤ 1/2` the
conclusion can fail.

## Main results

* `MeasureTheory.Measure.exists_eventually_sum_convolutionPower_Icc_le_rpow`: the indices
  `n ≤ 1 / F((δ x, ∞))` contribute at most `C (1 + h) δ ^ (2 α - 1)` to
  `x F((x, ∞)) ∑ n, F^{∗n}([x, x + h])`, for all large `x`.
* `MeasureTheory.Measure.exists_sum_convolutionPower_Icc_le`: the `ε`-`δ` form.

## Implementation notes

By the local large deviation bound
(`MeasureTheory.Measure.exists_measureReal_convolutionPower_Icc_le`) the sum over the small indices
is at most a multiple of `F((x, ∞)) ∑ n / a n`, where `a` is a quantile norming. Karamata's theorem
for the sequence `n / a n`, of index `1 - 1 / α > -1`, gives its order.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, §4.1.
-/

public section

open MeasureTheory Filter Set Topology TauCeti
open scoped NNReal

namespace MeasureTheory.Measure

variable {α : ℝ}

/-- For a tail of index `-α`, `α > 1/2`, and a positive quantile norming `a`, the partial sums of
`k / a k` are at most of the order `n ^ 2 / a n` of a sum of `n` terms equal to the last one. -/
private theorem exists_eventually_sum_natCast_div_le {F : Measure ℝ≥0} [IsFiniteMeasure F]
    (hα : 1 / 2 < α) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) / a k ≤ K * (n * (n / a n)) := by
  have hα0 : 0 < α := one_half_pos.trans hα
  have hinv : α⁻¹ < 2 := by rw [inv_lt_comm₀ hα0 two_pos]; linarith
  have hreg : IsRegularlyVarying (1 - α⁻¹) fun x ↦ (⌈x⌉₊ : ℝ) / a ⌈x⌉₊ := by
    have h := (isRegularlyVarying_natCeil_rpow 1).mul
      (hF.isRegularlyVarying_natCeil_of_tendsto_mul (antitone_tailFn _)
        (neg_neg_of_pos hα0) one_ne_zero ha).inv
    simpa only [Real.rpow_one, inv_neg, neg_neg, ← sub_eq_add_neg, ← div_eq_mul_inv] using h
  have hL : 0 < 1 - α⁻¹ + 1 := by linarith
  refine ⟨2 / (1 - α⁻¹ + 1), by positivity, ?_⟩
  filter_upwards [(IsRegularlyVarying.tendsto_natCast_mul_div_sum_Icc_of_natCeil
    (a := fun k ↦ (k : ℝ) / a k) hreg (by linarith)).eventually_const_lt (half_lt_self hL)]
    with n hn
  have hsum : ∑ k ∈ Finset.range (n + 1), (k : ℝ) / a k = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / a k := by
    rw [Nat.range_succ_eq_Icc_zero, Finset.sum_Icc_zero_eq_sum_Icc_one (by simp)]
  have hS : 0 < ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / a k := by
    refine (Finset.sum_nonneg fun k _ ↦ div_nonneg k.cast_nonneg (hpos k).le).lt_of_ne fun h ↦ ?_
    rw [← h, div_zero] at hn
    linarith
  rw [hsum]
  rw [lt_div_iff₀ hS] at hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  linarith

/-- The number `N = ⌊1 / F((δ x, ∞))⌋` of indices up to the scale `δ x` tends to `∞`, and
`N F((δ x, ∞)) → 1`. -/
private theorem tendsto_natFloor_inv_tailFn {F : Measure ℝ≥0} (hpos : ∀ x, 0 < tailFn F x) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊) atTop atTop ∧
      Tendsto (fun x : ℝ ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊ * tailFn F (δ * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x ↦ (tailFn F (δ * x))⁻¹) atTop atTop :=
    ((tendsto_nhdsWithin_iff.2 ⟨tendsto_tailFn_atTop F, .of_forall hpos⟩).comp
      (tendsto_id.const_mul_atTop hδ)).inv_tendsto_nhdsGT_zero
  exact ⟨tendsto_nat_floor_atTop.comp hinv,
    ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hinv).congr fun x ↦ by
      simp only [Function.comp_apply, div_inv_eq_mul]⟩

/-- With `N = ⌊1 / F((δ x, ∞))⌋`, the product
`x F((x, ∞)) ^ 2 N ^ 2 / a N` tends to `δ ^ (2 α - 1)`. -/
private theorem tendsto_mul_tailFn_sq_mul_div {F : Measure ℝ≥0} [IsFiniteMeasure F] (hα : 0 < α)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ x * tailFn F x ^ 2 *
      (⌊(tailFn F (δ * x))⁻¹⌋₊ * (⌊(tailFn F (δ * x))⁻¹⌋₊ / a ⌊(tailFn F (δ * x))⁻¹⌋₊))) atTop
      (𝓝 (δ ^ (2 * α - 1))) := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  set N : ℝ → ℕ := fun x ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊
  have hδx : Tendsto (fun x : ℝ ↦ δ * x) atTop atTop := tendsto_id.const_mul_atTop hδ
  obtain ⟨hN, h1⟩ : Tendsto N atTop atTop ∧ Tendsto (fun x ↦ N x * tailFn F (δ * x)) atTop (𝓝 1) :=
    tendsto_natFloor_inv_tailFn hpos hδ
  -- `N F((x, ∞)) → δ ^ α`.
  have h2 : Tendsto (fun x ↦ N x * tailFn F x) atTop (𝓝 (δ ^ α)) := by
    have h := h1.div (hF.tendsto_div δ hδ) (Real.rpow_pos_of_pos hδ _).ne'
    rw [Real.rpow_neg hδ.le, one_div, inv_inv] at h
    refine h.congr fun x ↦ ?_
    have := (hpos (δ * x)).ne'
    have := (hpos x).ne'
    simp only [Pi.div_apply, mul_comm x δ]
    field_simp
  -- `a N ∼ δ x`, since the tails at both points are asymptotic to `1 / N`.
  have h3 : Tendsto (fun x ↦ a (N x) / (δ * x)) atTop (𝓝 1) := by
    have h := hF.tendsto_div_of_tendsto_comp_div (antitone_tailFn F) (neg_neg_of_pos hα) one_pos hδx
      (b := fun x ↦ a (N x)) ?_
    · rwa [Real.one_rpow] at h
    · have h := (ha.comp hN).div h1 one_ne_zero
      rw [div_one] at h
      refine h.congr' ?_
      filter_upwards [hN.eventually_ne_atTop 0] with x hx
      have := (hpos (δ * x)).ne'
      have : (N x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hx
      simp only [Pi.div_apply, Function.comp_apply]
      field_simp
  have h := ((h2.pow 2).mul (h3.inv₀ one_ne_zero)).mul_const δ⁻¹
  have hval : (δ ^ α) ^ 2 * 1⁻¹ * δ⁻¹ = δ ^ (2 * α - 1) := by
    rw [Real.rpow_sub_one hδ.ne', mul_comm 2 α, Real.rpow_mul hδ.le, Real.rpow_two]
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hNx : N x = ⌊(tailFn F (δ * x))⁻¹⌋₊ := rfl
  rw [inv_div, ← hNx]
  field_simp

/-- **Small indices are negligible for `α > 1/2`.** Let `F` be a probability measure on `ℝ≥0` whose
tail is regularly varying with index `-α`, `1/2 < α < 1`. There is `C` such that, for every
`δ > 0`, all large `x` and all `h`,

`x F((x, ∞)) ∑_{n ≤ 1 / F((δ x, ∞))} F^{∗n}([x, x + h]) ≤ C (1 + h) δ ^ (2 α - 1)`.

The exponent `2 α - 1` is positive, so the left side is small for small `δ`, uniformly in
large `x`. -/
theorem exists_eventually_sum_convolutionPower_Icc_le_rpow (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hα : α ∈ Ioo (1 / 2) 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    ∃ C, ∀ δ > (0 : ℝ), ∀ᶠ x : ℝ≥0 in atTop, ∀ h : ℝ≥0,
      x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
        (F.convolutionPower n).real (Icc x (x + h)) ≤ C * (1 + h) * δ ^ (2 * α - 1) := by
  have hα0 : 0 < α := one_half_pos.trans hα.1
  obtain ⟨a', ha'pos, ha'⟩ := hF.exists_tendsto_mul_comp (antitone_tailFn F) (neg_neg_of_pos hα0)
  set a : ℕ → ℝ := fun n ↦ a' n
  have hapos (n : ℕ) : 0 < a n := ha'pos n
  have ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1) :=
    ha'.comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := F.exists_measureReal_convolutionPower_Icc_le ⟨hα0, hα.2⟩ hF hapos ha
  obtain ⟨K, hK0, hK⟩ := exists_eventually_sum_natCast_div_le hα.1 hF hapos ha
  refine ⟨|C| * K * 2, fun δ hδ ↦ ?_⟩
  have hN := (tendsto_natFloor_inv_tailFn (hF.pos_of_antitone (antitone_tailFn F)) hδ).1
  have hlim := tendsto_mul_tailFn_sq_mul_div hα0 hF ha hδ
  have hcoe : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hδα : 0 < δ ^ (2 * α - 1) := by positivity
  filter_upwards [eventually_ne_atTop 0, hcoe.eventually (hN.eventually hK),
    hcoe.eventually (hlim.eventually_le_const (by linarith : _ < 2 * δ ^ (2 * α - 1)))]
    with x hx hsum hle h
  set N := ⌊(tailFn F (δ * x))⁻¹⌋₊
  have hT := tailFn_nonneg F x
  have hterm (n : ℕ) : (F.convolutionPower n).real (Icc x (x + h)) ≤
      |C| * (1 + h) * tailFn F x * (n / a n) := by
    refine (hC n x h (pos_iff_ne_zero.2 hx)).trans ?_
    have := hapos n
    calc _ ≤ |C| * (1 + h) * n * tailFn F x / a n := by gcongr; exact le_abs_self C
      _ = _ := by ring
  calc _ ≤ x * tailFn F x * ∑ n ∈ Finset.range (N + 1),
        |C| * (1 + h) * tailFn F x * ((n : ℝ) / a n) := by gcongr with n; exact hterm n
    _ ≤ x * tailFn F x * (|C| * (1 + h) * tailFn F x * (K * (N * (N / a N)))) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = |C| * K * (1 + h) * (x * tailFn F x ^ 2 * (N * (N / a N))) := by ring
    _ ≤ |C| * K * (1 + h) * (2 * δ ^ (2 * α - 1)) := by gcongr
    _ = _ := by ring

/-- **Small indices are negligible for `α > 1/2`**, in the `ε`-`δ` form. Let `F` be a probability
measure on `ℝ≥0` whose tail is regularly varying with index `-α`, `1/2 < α < 1`. For all `h` and
`ε > 0` there is `δ > 0` such that
`x F((x, ∞)) ∑_{n ≤ 1 / F((δ x, ∞))} F^{∗n}([x, x + h]) ≤ ε` for all large `x`. -/
theorem exists_sum_convolutionPower_Icc_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hα : α ∈ Ioo (1 / 2) 1) (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ x : ℝ≥0 in atTop,
      x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
        (F.convolutionPower n).real (Icc x (x + h)) ≤ ε := by
  obtain ⟨C, hC⟩ := F.exists_eventually_sum_convolutionPower_Icc_le_rpow hα hF
  have hlim : Tendsto (fun δ : ℝ ↦ C * (1 + h) * δ ^ (2 * α - 1)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.rpow_const_nhds_zero (by linarith [hα.1])).const_mul (C * (1 + h))
  obtain ⟨δ, hδε, hδ⟩ := (((hlim.eventually_le_const hε).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨δ, hδ, (hC δ hδ).mono fun x hx ↦ (hx h).trans hδε⟩

end MeasureTheory.Measure
