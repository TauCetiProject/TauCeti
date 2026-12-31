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
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.SpecialFunctions.Pow.Real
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
is at most a multiple of `F((x, ∞)) ∑ n / a n`, where `a` is a quantile norming. As `1 / α < 2`,
`TauCeti.IsRegularlyVarying.exists_forall_sum_Icc_natFloor_inv_rpow_div_le` bounds `∑ n / a n` by a
multiple of `1 / (F((δ x, ∞)) ^ 2 δ x)`, and `F((x, ∞)) / F((δ x, ∞)) → δ ^ α`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, §4.1.
-/

public section

open MeasureTheory Filter Set Topology TauCeti
open scoped NNReal

namespace MeasureTheory.Measure

variable {α : ℝ}

/-- If `U` is regularly varying with index `-α`, then `(U x / U (δ x)) ^ 2 / δ → δ ^ (2 α - 1)`. -/
private theorem tendsto_inv_div_sq_div {U : ℝ → ℝ} (h : IsRegularlyVarying (-α) U) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ (U (δ * x) / U x)⁻¹ ^ 2 / δ) atTop (𝓝 (δ ^ (2 * α - 1))) := by
  have hlim := (((h.tendsto_div δ hδ).inv₀ (Real.rpow_pos_of_pos hδ _).ne').pow 2).div_const δ
  rw [Real.rpow_neg hδ.le, inv_inv, ← Real.rpow_mul_natCast hδ.le, Nat.cast_ofNat,
    mul_comm α 2, ← Real.rpow_sub_one hδ.ne'] at hlim
  simpa only [mul_comm δ] using hlim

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
  obtain ⟨C, hC⟩ := F.exists_measureReal_convolutionPower_Icc_le ⟨hα0, hα.2⟩ hF hapos ha h
  have hinv : α⁻¹ < 2 := by rw [inv_lt_comm₀ hα0 two_pos]; linarith [hα.1]
  obtain ⟨K, hK0, hK⟩ := hF.exists_forall_sum_Icc_natFloor_inv_rpow_div_le (antitone_tailFn F)
    (neg_neg_of_pos hα0) (fun n _ ↦ hapos n) one_ne_zero ha (β := 1)
    (by rw [inv_neg, neg_neg]; linarith)
  refine ⟨|C| * K * 2, fun δ hδ ↦ ?_⟩
  have hδα : 0 < δ ^ (2 * α - 1) := by positivity
  have hlim := tendsto_inv_div_sq_div hF hδ
  have hcoe : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  filter_upwards [eventually_gt_atTop 0,
    hcoe.eventually (hlim.eventually_le_const (by linarith : _ < 2 * δ ^ (2 * α - 1)))]
    with x hx hle
  have hT := tailFn_nonneg F x
  have hterm (n : ℕ) : (F.convolutionPower n).real (Icc x (x + h)) ≤
      |C| * tailFn F x * (n / a n) := by
    refine (hC n x hx).trans ?_
    have := hapos n
    calc _ ≤ |C| * n * tailFn F x / a n := by gcongr; exact le_abs_self C
      _ = _ := by ring
  have hsum := hK (δ * x) (by positivity)
  simp only [Real.rpow_one, one_add_one_eq_two, Real.rpow_two] at hsum
  calc _ ≤ x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
        |C| * tailFn F x * ((n : ℝ) / a n) := by gcongr with n; exact hterm n
    _ ≤ x * tailFn F x * (|C| * tailFn F x * (K * ((tailFn F (δ * x))⁻¹ ^ 2 / (δ * x)))) := by
        rw [← Finset.mul_sum, Nat.range_succ_eq_Icc_zero,
          Finset.sum_Icc_zero_eq_sum_Icc_one (by simp)]
        gcongr
    _ = |C| * K * ((tailFn F (δ * x) / tailFn F x)⁻¹ ^ 2 / δ) := by
        rw [inv_div]; field_simp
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
