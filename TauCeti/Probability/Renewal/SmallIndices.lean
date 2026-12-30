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
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.InverseFloor
import TauCeti.Probability.Renewal.LargeDeviation

/-!
# Small indices in the renewal sum of a regularly varying tail

Let `F` be a probability measure on `ℝ≥0` whose tail `F((x, ∞))` is regularly varying with index
`-α`, `1/2 < α < 1`. The renewal measure of `F` gives the window `[x, x + h]` the mass
`∑ n, F^{∗n}([x, x + h])`. Strong renewal theorems describe this mass on the scale
`1 / (x F((x, ∞)))`. This file shows that, for a fixed length `h` and small `δ`, the
indices `n ≤ 1 / F((δ x, ∞))`, for which the `n`-th arrival time is typically small compared with
`x`, contribute at most a small multiple of `1 / (x F((x, ∞)))` for all large `x`.

This is the estimate that turns a local limit theorem into a strong renewal theorem. No assumption
is made on the local behaviour of `F`, which may be lattice or have atoms; for `α ≤ 1/2` the
conclusion can fail.

## Main results

* `MeasureTheory.Measure.exists_eventually_mul_tailFn_mul_sum_convolutionPower_Icc_le_rpow`:
  the indices `n ≤ 1 / F((δ x, ∞))` contribute at most `C δ ^ (2 α - 1)` to
  `x F((x, ∞)) ∑ n, F^{∗n}([x, x + h])` for all large `x`, where `C` depends on `F` and `h` only.
* `MeasureTheory.Measure.exists_sum_convolutionPower_Icc_le`: the `ε`-`δ` form.

## Implementation notes

By the local large deviation bound
(`MeasureTheory.Measure.exists_measureReal_convolutionPower_Icc_le`) the sum over the small indices
is at most a multiple of `F((x, ∞)) ∑ n / a n`, where `a` is a quantile norming. Karamata's
theorem for the sequence `n / a n`, of index `1 - 1 / α > -1`, gives the order of `∑ n / a n`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, §4.1.
-/

public section

open MeasureTheory Filter Set Topology TauCeti
open scoped NNReal

namespace MeasureTheory.Measure

variable {α : ℝ}

/-- For a nonincreasing `U` of index `-α`, `α > 1/2`, and a norming `a` of `U`, the partial sums of
`k / a k` are at most of the order `n ^ 2 / a n` of a sum of `n` terms equal to the last one. -/
private theorem exists_eventually_sum_natCast_div_le {U : ℝ → ℝ} (hα : 1 / 2 < α)
    (h : IsRegularlyVarying (-α) U) (hU : Antitone U) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * U (a n)) atTop (𝓝 1)) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) / a k ≤ K * (n * (n / a n)) := by
  have hα0 : 0 < α := one_half_pos.trans hα
  have hinv : α⁻¹ < 2 := by rw [inv_lt_comm₀ hα0 two_pos]; linarith
  have hreg : IsRegularlyVarying (1 - α⁻¹) fun x ↦ (⌈x⌉₊ : ℝ) / a ⌈x⌉₊ := by
    have h := (isRegularlyVarying_natCeil_rpow 1).mul
      (h.isRegularlyVarying_natCeil_of_tendsto_mul hU (neg_neg_of_pos hα0) one_ne_zero ha).inv
    simpa only [Real.rpow_one, inv_neg, neg_neg, ← sub_eq_add_neg, ← div_eq_mul_inv] using h
  obtain ⟨K, hK, hle⟩ := IsRegularlyVarying.exists_eventually_sum_Icc_le_of_natCeil
    (a := fun k ↦ (k : ℝ) / a k) hreg (by linarith)
  refine ⟨K, hK, hle.mono fun n hn ↦ ?_⟩
  rwa [Nat.range_succ_eq_Icc_zero, Finset.sum_Icc_zero_eq_sum_Icc_one (by simp)]

/-- For a nonincreasing `U` of index `-α`, `α > 0`, and a norming `a` of `U`, with
`N = ⌊1 / U (δ x)⌋`, the product `x U(x) ^ 2 N ^ 2 / a N` tends to `δ ^ (2 α - 1)`. -/
private theorem tendsto_mul_sq_mul_natFloor_div {U : ℝ → ℝ} (hα : 0 < α)
    (h : IsRegularlyVarying (-α) U) (hU : Antitone U) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * U (a n)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ x * U x ^ 2 *
      (⌊(U (δ * x))⁻¹⌋₊ * (⌊(U (δ * x))⁻¹⌋₊ / a ⌊(U (δ * x))⁻¹⌋₊))) atTop
      (𝓝 (δ ^ (2 * α - 1))) := by
  have hδx : Tendsto (fun x : ℝ ↦ δ * x) atTop atTop := tendsto_id.const_mul_atTop hδ
  have hpos := h.pos_of_antitone hU
  have hN := (tendsto_natFloor_inv_mul_self (tendsto_nhdsWithin_iff.2
    ⟨h.tendsto_nhds_zero hU.measurable (neg_neg_of_pos hα), .of_forall hpos⟩)).comp hδx
  have hratio := (h.tendsto_div δ hδ).inv₀ (Real.rpow_pos_of_pos hδ _).ne'
  have haN := (h.tendsto_comp_natFloor_inv_div hU (neg_neg_of_pos hα) one_ne_zero ha).comp hδx
  rw [Real.one_rpow] at haN
  have hlim := (((hN.mul hratio).pow 2).mul (haN.inv₀ one_ne_zero)).mul_const δ⁻¹
  have hval : (1 * (δ ^ (-α))⁻¹) ^ 2 * 1⁻¹ * δ⁻¹ = δ ^ (2 * α - 1) := by
    rw [Real.rpow_neg hδ.le, inv_inv, Real.rpow_sub_one hδ.ne', mul_comm 2 α,
      Real.rpow_mul hδ.le, Real.rpow_two]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have := (hpos (δ * x)).ne'
  simp only [Function.comp_apply, mul_comm x δ, inv_div]
  field_simp

/-- **Small indices are negligible for `α > 1/2`**, in quantitative form. Let `F` be a probability
measure on `ℝ≥0` whose tail is regularly varying with index `-α`, `1/2 < α < 1`, and let `h ≥ 0`.
There is `C`, independent of `δ`, such that for every `δ > 0` and all large `x`

`x F((x, ∞)) ∑_{n ≤ 1 / F((δ x, ∞))} F^{∗n}([x, x + h]) ≤ C δ ^ (2 α - 1)`.

The exponent `2 α - 1` is positive, so the right side tends to `0` as `δ ↓ 0`. -/
theorem exists_eventually_mul_tailFn_mul_sum_convolutionPower_Icc_le_rpow
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hα : α ∈ Ioo (1 / 2) 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) :
    ∃ C, ∀ δ > (0 : ℝ), ∀ᶠ x : ℝ≥0 in atTop,
      x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
        (F.convolutionPower n).real (Icc x (x + h)) ≤ C * δ ^ (2 * α - 1) := by
  have hα0 : 0 < α := one_half_pos.trans hα.1
  obtain ⟨a', ha'pos, ha'⟩ := hF.exists_tendsto_mul_comp (antitone_tailFn F) (neg_neg_of_pos hα0)
  set a : ℕ → ℝ := fun n ↦ a' n
  have hapos (n : ℕ) : 0 < a n := ha'pos n
  have ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1) :=
    ha'.comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ :=
    F.exists_measureReal_convolutionPower_Icc_le ⟨hα0, hα.2⟩ hF hapos ha h
  obtain ⟨K, hK0, hK⟩ := exists_eventually_sum_natCast_div_le hα.1 hF (antitone_tailFn F) ha
  refine ⟨|C| * K * 2, fun δ hδ ↦ ?_⟩
  have hN : Tendsto (fun x ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊) atTop atTop :=
    tendsto_natFloor_inv_atTop ((tendsto_nhdsWithin_iff.2
      ⟨tendsto_tailFn_atTop F, hF.eventually_pos⟩).comp (tendsto_id.const_mul_atTop hδ))
  have hlim := tendsto_mul_sq_mul_natFloor_div hα0 hF (antitone_tailFn F) ha hδ
  have hcoe : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hδα : 0 < δ ^ (2 * α - 1) := by positivity
  filter_upwards [eventually_ne_atTop 0, hcoe.eventually (hN.eventually hK),
    hcoe.eventually (hlim.eventually_le_const (by linarith : _ < 2 * δ ^ (2 * α - 1)))]
    with x hx hsum hle
  set N := ⌊(tailFn F (δ * x))⁻¹⌋₊
  have hT := tailFn_nonneg F x
  have hterm (n : ℕ) : (F.convolutionPower n).real (Icc x (x + h)) ≤
      |C| * tailFn F x * (n / a n) := by
    refine (hC n x (pos_iff_ne_zero.2 hx)).trans ?_
    have := hapos n
    calc _ ≤ |C| * n * tailFn F x / a n := by gcongr; exact le_abs_self C
      _ = _ := by ring
  calc _ ≤ x * tailFn F x * ∑ n ∈ Finset.range (N + 1),
        |C| * tailFn F x * ((n : ℝ) / a n) := by gcongr with n; exact hterm n
    _ ≤ x * tailFn F x * (|C| * tailFn F x * (K * (N * (N / a N)))) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = |C| * K * (x * tailFn F x ^ 2 * (N * (N / a N))) := by ring
    _ ≤ |C| * K * (2 * δ ^ (2 * α - 1)) := by gcongr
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
  obtain ⟨C, hC⟩ :=
    F.exists_eventually_mul_tailFn_mul_sum_convolutionPower_Icc_le_rpow hα hF h
  obtain ⟨δ, hδ, hδε⟩ := Real.exists_pos_mul_rpow_lt C hε
    (by linarith [hα.1] : 2 * α - 1 ≠ 0)
  exact ⟨δ, hδ, (hC δ hδ).mono fun x hx ↦ hx.trans hδε.le⟩

end MeasureTheory.Measure
