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

The estimate adapts `New.Exchange.tsum_div_norm_pow_le_of_separated` in
[`New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean`][short-proof] of lsernau/grh-lean.
There `New.Exchange.norm_poincare_period_sub_le` uses it to sum the nonidentity terms.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
-/

open Module

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

public section

/-- If `d² ≤ dist (v i) (v j)` whenever `i ≠ j`, the distinguished point is within `d` of `x`,
and `d ≥ 6`, the sum of `(d / dist (v i) x)^p` away from the distinguished point converges
and is at most `10 / d` for natural `p` exceeding the real dimension. -/
theorem summable_and_tsum_div_dist_pow_le_of_separated {v : ι → E} {x : E} {base : ι} {d : ℝ}
    (hd : 6 ≤ d) (hsep : Pairwise fun i j ↦ d ^ 2 ≤ dist (v i) (v j))
    (hbase : dist (v base) x ≤ d) {p : ℕ} (hp : finrank ℝ E < p) :
    Summable (fun i : {i // i ≠ base} ↦ (d / dist (v i) x) ^ p) ∧
      ∑' i : {i // i ≠ base}, (d / dist (v i) x) ^ p ≤ 10 / d := by
  have hd₀ : 0 < d := by linarith
  have hd₁ : 0 < d - 1 := by linarith
  have hδ : 0 < d ^ 2 - d := by nlinarith only [mul_pos hd₀ hd₁]
  have hsep' : Pairwise fun i j : {i // i ≠ base} ↦ d ^ 2 - d ≤ dist (v i) (v j) :=
    (hsep.comp_of_injective Subtype.val_injective).mono fun _ _ h ↦
      (sub_le_self _ hd₀.le).trans h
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
