/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.SeparatedSum

/-!
# Packing bound for deep-level Poincaré periods

When the last columns at distinct indices are at least `d²` apart and the distinguished column
is within `d` of the centre, the normalized inverse-power sum over the other columns is at most
`10 / d` for `d ≥ 6` and natural exponents above the real dimension.

This is the packing step in `New.Exchange.norm_poincare_period_sub_le` in
[`New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean`][short-proof] of lsernau/grh-lean.
It is used there to sum the nonidentity terms of a period of a deep-level Poincaré series.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
-/

open Module

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For natural exponents strictly above the dimension, the geometric sum is at most two,
so the packing bound simplifies to `(5 / δ)^p`. -/
private theorem summable_and_tsum_inv_dist_pow_le_of_separated {v : ι → E} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hsep : Pairwise fun i j ↦ δ ≤ dist (v i) (v j))
    (hr : ∀ i, δ ≤ dist (v i) x) {p : ℕ} (hp : finrank ℝ E < p) :
    Summable (fun i ↦ (dist (v i) x)⁻¹ ^ p) ∧
      ∑' i, (dist (v i) x)⁻¹ ^ p ≤ (5 / δ) ^ p := by
  let D := finrank ℝ E
  let q : ℝ := (1 / 2) ^ ((p : ℝ) - (D : ℝ))
  obtain ⟨hs, hsum⟩ := summable_and_tsum_dist_rpow_neg_le_of_separated hδ hsep hr
    (p := (p : ℝ)) (by exact_mod_cast hp)
  simp only [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast] at hs hsum
  have hgap : 1 ≤ (p : ℝ) - (D : ℝ) := by
    have h : (D : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hq : q ≤ 1 / 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hgap
  have hgeom : (1 - q)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hs, hsum.trans ?_⟩
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  calc
    _ ≤ (5 : ℝ) ^ D * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 5 ^ (D + 1) := by rw [pow_succ]; gcongr; norm_num
    _ ≤ 5 ^ p := pow_le_pow_right₀ (by norm_num) hp

public section

/-- If `d² ≤ dist (v i) (v j)` whenever `i ≠ j`, the distinguished point is within `d` of `x`,
and `d ≥ 6`, the sum of `(d / dist (v i) x)^p` away from the distinguished point converges
and is at most `10 / d` for `p` exceeding the real dimension. -/
theorem summable_and_tsum_div_dist_pow_le_of_separated {v : ι → E} {x : E} {base : ι} {d : ℝ}
    (hd : 6 ≤ d) (hsep : Pairwise fun i j ↦ d ^ 2 ≤ dist (v i) (v j))
    (hbase : dist (v base) x ≤ d) {p : ℕ} (hp : finrank ℝ E < p) :
    Summable (fun i : {i // i ≠ base} ↦ (d / dist (v i) x) ^ p) ∧
      ∑' i : {i // i ≠ base}, (d / dist (v i) x) ^ p ≤ 10 / d := by
  have hd₀ : 0 < d := by linarith
  have hd₁ : 0 < d - 1 := by linarith
  have hδ : 0 < d ^ 2 - d := by nlinarith only [mul_pos hd₀ hd₁]
  have hsep' : Pairwise fun i j : {i // i ≠ base} ↦ d ^ 2 - d ≤ dist (v i) (v j) :=
    fun i j hij ↦ (sub_le_self _ hd₀.le).trans (hsep (mt Subtype.ext hij))
  have hr (i : {i // i ≠ base}) : d ^ 2 - d ≤ dist (v i) x := by
    have h := (hsep i.property).trans (dist_triangle_right (v i) (v base) x)
    linarith only [h, hbase]
  obtain ⟨hs, hsum⟩ := summable_and_tsum_inv_dist_pow_le_of_separated hδ hsep' hr hp
  simp only [div_eq_mul_inv d, mul_pow]
  refine ⟨hs.mul_left _, ?_⟩
  calc
    _ = d ^ p * ∑' i : {i // i ≠ base}, (dist (v i) x)⁻¹ ^ p := tsum_mul_left
    _ ≤ d ^ p * (5 / (d ^ 2 - d)) ^ p := by gcongr
    _ = (5 / (d - 1)) ^ p := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ 5 / (d - 1) := pow_le_of_le_one (by positivity) ((div_le_one hd₁).mpr (by linarith))
      (by omega)
    _ ≤ 10 / d := (div_le_div_iff₀ hd₁ hd₀).mpr (by linarith)

end

end TauCeti
