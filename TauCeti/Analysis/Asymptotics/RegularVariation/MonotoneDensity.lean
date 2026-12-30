/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecificLimits.PartialSumSeries

/-!
# The monotone density theorem for sequences

Let `G` be a regularly varying function with index `ρ`, not necessarily measurable, and let the
partial sums of a real sequence `u` satisfy `(u 0 + ⋯ + u ⌊y⌋) / G y → d` as `y → ∞` through the
reals. If `u` is eventually monotone, nondecreasing or nonincreasing, then `y u ⌊y⌋ / G y → ρ d`:
the asymptotics of the partial sums can be differentiated.

For a nondecreasing `u` and a fixed ratio `r ≠ 1`, `r > 0`, the mean of `u` between `y` and `r y`
is at least `u ⌊y⌋` if `r > 1` and at most `u ⌊y⌋` if `r < 1`. On the scale `G y / y` this mean
tends to `d (r ^ ρ - 1) / (r - 1)`, which tends to `ρ d` as `r → 1`.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_mul_natFloor_div`: the monotone density theorem for the
  partial sums at real arguments.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, Theorem 1.7.2, for the
  version for functions.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, p. 435.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ρ d : ℝ} {u : ℕ → ℝ} {G : ℝ → ℝ}

/-- The number of integers between `y` and `r y`, divided by `y`, tends to `r - 1`. -/
private theorem tendsto_natFloor_sub_div {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun y : ℝ ↦ (⌊y * r⌋₊ - ⌊y⌋₊ : ℝ) / y) atTop (𝓝 (r - 1)) := by
  simpa only [mul_comm r, ← sub_div] using
    (tendsto_nat_floor_mul_div_atTop hr).sub tendsto_nat_floor_div_atTop

/-- The mean of `u` between `y` and `r y`, on the scale `G y / y`, tends to
`d (r ^ ρ - 1) / (r - 1)`; for `r = 1` both are `0` by the convention `0⁻¹ = 0`. -/
private theorem IsRegularlyVarying.tendsto_mean_natFloor (hG : IsRegularlyVarying ρ G)
    (hs : Tendsto (fun y ↦ (∑ k ∈ Finset.range (⌊y⌋₊ + 1), u k) / G y) atTop (𝓝 d)) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun y ↦ (∑ k ∈ Finset.range (⌊y * r⌋₊ + 1), u k -
      ∑ k ∈ Finset.range (⌊y⌋₊ + 1), u k) / G y * ((⌊y * r⌋₊ - ⌊y⌋₊ : ℝ) / y)⁻¹) atTop
      (𝓝 ((d * r ^ ρ - d) * (r - 1)⁻¹)) := by
  rcases eq_or_ne r 1 with rfl | hr1
  · simp
  have hmt : Tendsto (fun y : ℝ ↦ y * r) atTop atTop := tendsto_id.atTop_mul_const hr
  refine Tendsto.mul ?_ ((tendsto_natFloor_sub_div hr.le).inv₀ (sub_ne_zero.2 hr1))
  refine (((hs.comp hmt).mul (hG.tendsto_div r hr)).sub hs).congr' ?_
  filter_upwards [hmt.eventually hG.eventually_pos] with y hy
  rw [Function.comp_apply, div_mul_div_cancel₀ hy.ne', sub_div]

/-- The monotone density theorem for a nondecreasing sequence. -/
private theorem IsRegularlyVarying.tendsto_mul_natFloor_div_of_monotoneOn
    (hG : IsRegularlyVarying ρ G) {N : ℕ} (hu : MonotoneOn u (Ici N))
    (hs : Tendsto (fun y ↦ (∑ k ∈ Finset.range (⌊y⌋₊ + 1), u k) / G y) atTop (𝓝 d)) :
    Tendsto (fun y ↦ y * u ⌊y⌋₊ / G y) atTop (𝓝 (ρ * d)) := by
  -- As `r → 1`, the limits of the means tend to `ρ d`.
  have hslope : Tendsto (fun r : ℝ ↦ (d * r ^ ρ - d) * (r - 1)⁻¹) (𝓝[≠] 1) (𝓝 (ρ * d)) := by
    have := (Real.hasDerivAt_rpow_const (x := 1) (p := ρ) (.inl one_ne_zero)).tendsto_slope
    simp only [Real.one_rpow, mul_one] at this
    refine (this.mul_const d).congr fun r ↦ ?_
    rw [slope_def_field, Real.one_rpow]
    ring
  -- For `y` large, compare `u ⌊y⌋` with the mean of `u` between `y` and `r y`.
  have hle {r : ℝ} (hr : 0 < r) : ∀ᶠ y in atTop,
      ((⌊y * r⌋₊ - ⌊y⌋₊ : ℝ) / y) * (y * u ⌊y⌋₊ / G y) ≤
        (∑ k ∈ Finset.range (⌊y * r⌋₊ + 1), u k - ∑ k ∈ Finset.range (⌊y⌋₊ + 1), u k) / G y := by
    have hmt : Tendsto (fun y : ℝ ↦ ⌊y * r⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_mul_const hr)
    filter_upwards [hG.eventually_pos, hmt.eventually_ge_atTop N,
      tendsto_nat_floor_atTop.eventually_ge_atTop N, eventually_gt_atTop 0] with y ha hm hn hy
    refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (hu.sub_mul_le_sum_range_sub hm hn) ha.le)
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hy.ne']
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨r, hrb, hr0, hr1⟩ := (((hslope.mono_left (nhdsLT_le_nhdsNE 1)).eventually_const_lt
      hb).and (Ioo_mem_nhdsLT one_pos)).exists
    filter_upwards [hle hr0, (tendsto_natFloor_sub_div hr0.le).eventually_lt_const (sub_neg.2 hr1),
      (hG.tendsto_mean_natFloor hs hr0).eventually_const_lt hrb] with y h1 h2 h3
    refine h3.trans_le ?_
    rwa [← div_eq_mul_inv, div_le_iff_of_neg h2, mul_comm]
  · obtain ⟨r, hrb, hr1⟩ := (((hslope.mono_left (nhdsGT_le_nhdsNE 1)).eventually_lt_const
      hb).and self_mem_nhdsWithin).exists
    have hr0 : 0 < r := one_pos.trans hr1
    filter_upwards [hle hr0, (tendsto_natFloor_sub_div hr0.le).eventually_const_lt (sub_pos.2 hr1),
      (hG.tendsto_mean_natFloor hs hr0).eventually_lt_const hrb] with y h1 h2 h3
    refine lt_of_le_of_lt ?_ h3
    rwa [← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]

/-- **The monotone density theorem for sequences.** Let `G` be regularly
varying with index `ρ`, not necessarily measurable, and let `u` be nondecreasing or nonincreasing
from some index on. If `(u 0 + ⋯ + u ⌊y⌋) / G y → d` as `y → ∞` through the reals, then
`y u ⌊y⌋ / G y → ρ d`. -/
theorem IsRegularlyVarying.tendsto_mul_natFloor_div (hG : IsRegularlyVarying ρ G)
    (hu : ∃ N, MonotoneOn u (Ici N) ∨ AntitoneOn u (Ici N))
    (hs : Tendsto (fun y ↦ (∑ k ∈ Finset.range (⌊y⌋₊ + 1), u k) / G y) atTop (𝓝 d)) :
    Tendsto (fun y ↦ y * u ⌊y⌋₊ / G y) atTop (𝓝 (ρ * d)) := by
  obtain ⟨N, hu | hu⟩ := hu
  · exact hG.tendsto_mul_natFloor_div_of_monotoneOn hu hs
  · have := hG.tendsto_mul_natFloor_div_of_monotoneOn (u := fun n ↦ -u n) (d := -d) hu.neg
      (by simpa only [Finset.sum_neg_distrib, neg_div] using hs.neg)
    simpa only [mul_neg, neg_div, neg_neg] using this.neg

end TauCeti
