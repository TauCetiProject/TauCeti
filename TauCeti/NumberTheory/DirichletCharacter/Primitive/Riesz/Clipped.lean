/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.ClippedSum
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Clipped
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.ZeroFreeBox

/-!
# Riesz remainders from zero-free boxes and clipped sums

On a power window, a zero-free box makes the logarithmic-derivative truncation error small
uniformly across the window. A bound for the clipped Mangoldt sum at the same truncation
then bounds the Riesz remainder of a nontrivial primitive character. This is the analytic
transfer in Levent Alpöge's [quadratic twist selection argument][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis
-/

public section

open Filter Real
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti.PrimitiveDirichletCharacter

/-- For large `Y`, the bound `y^(1/2+τ)/2` for the clipped Mangoldt sum of a nontrivial primitive
character at `y ∈ [Y, Y^K]` implies the bound `y^(1/2+τ)` for its Riesz remainder there, provided
the character has a zero-free box of width `δ₀`. The cutoff is `⌊(Y^K)^(1/δ₀)⌋₊`, and the box
height `Q` must be at least both the conductor and `(Y^K)^(1/δ₀+3)`, with `log Q ≤ Y^b`.
The threshold is uniform in the character and the height. -/
theorem eventually_norm_rieszRemainder_le_of_zeroFree_box_of_clippedSum
    {δ₀ K b τ : ℝ} (hδ₀ : 0 < δ₀) (hwidth : δ₀ ≤ 1 / 2) (hgap : 2 * b < 1 / 2 + τ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {χ : PrimitiveDirichletCharacter}, χ ≠ 1 →
      ∀ {Q : ℝ}, (χ.level : ℝ) ≤ Q → (Y ^ K) ^ (1 / δ₀ + 3) ≤ Q → log Q ≤ Y ^ b →
      (∀ s : ℂ, 1 - δ₀ < s.re → |s.im| ≤ Q → χ.character.LFunction s ≠ 0) →
      ∀ y ∈ Set.Icc Y (Y ^ K),
        ‖clippedSum (Finset.Icc 1 ⌊(Y ^ K) ^ (1 / δ₀)⌋₊)
          (fun n ↦ (Λ n : ℂ) * χ.character n) y‖ ≤ y ^ (1 / 2 + τ) / 2 →
        ‖χ.rieszRemainder y‖ ≤ y ^ (1 / 2 + τ) := by
  by_cases hK : 1 ≤ K
  swap
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY χ _ Q _ _ _ _ y hy
    have hXY : Y ^ K < Y := by
      simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt hY (lt_of_not_ge hK)
    exact False.elim (hXY.not_ge (hy.1.trans hy.2))
  by_cases hτ : 0 ≤ 1 / 2 + τ
  swap
  · -- A negative target exponent forces a nonpositive height exponent, impossible for large Y.
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with Y hY χ _ Q _ hheight hlog
    have hb : b ≤ 0 := by linarith
    have hY₁ : 1 ≤ Y := by linarith
    have hYX : Y ≤ Y ^ K := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hY₁ hK
    have hX₁ := hY₁.trans hYX
    have hXQ : Y ^ K ≤ Q := by
      refine le_trans ?_ hheight
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hX₁
        (by linarith [one_div_pos.mpr hδ₀] : 1 ≤ 1 / δ₀ + 3)
    exact False.elim ((one_lt_log_of_three_le (hY.trans (hYX.trans hXQ))).not_ge
      (hlog.trans (rpow_le_one_of_one_le_of_nonpos hY₁ hb)))
  obtain ⟨d, hd, hd₁, hdgap⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ 2 * b + K * d < 1 / 2 + τ := by
    let d := min (1 / 2) ((1 / 2 + τ - 2 * b) / (2 * K))
    have hpos : 0 < 1 / 2 + τ - 2 * b := sub_pos.mpr hgap
    refine ⟨d, lt_min (by norm_num) (by positivity), (min_le_left ..).trans_lt (by norm_num), ?_⟩
    have h : d * (2 * K) ≤ 1 / 2 + τ - 2 * b :=
      (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith only [h, hpos]
  obtain ⟨C, _, htail⟩ := exists_norm_logDeriv_add_sum_vonMangoldt_div_le_of_zeroFree_box
    (mul_pos hd hδ₀) (mul_lt_of_lt_one_left hδ₀ hd₁) hwidth
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    DirichletCharacter.eventually_norm_rieszSum_add_mul_logDeriv_le_of_sum_min (C := C) hdgap hτ]
    with Y hY htransfer χ hχ Q hlevel hheight hlog hbox y hy hclip
  have hYX : Y ≤ Y ^ K := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y) hK
  have hX := hY.trans hYX
  have hcut : Y ^ K ≤ (Y ^ K) ^ (1 / δ₀) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y ^ K)
      ((le_div_iff₀ hδ₀).mpr (by linarith : 1 * δ₀ ≤ 1))
  have hlevel₁ : (1 : ℝ) ≤ χ.level := by exact_mod_cast χ.level.pos
  have hlog' : |log Q| ≤ Y ^ b := by
    rwa [abs_of_nonneg (log_nonneg (hlevel₁.trans hlevel))]
  have ht := htail χ.character ((χ.character_eq_one_iff).not.mpr hχ) hlevel hbox hX hheight
  simp only [← Finset.Icc_succ_left_eq_Ioc, mul_div_cancel_right₀ _ hδ₀.ne'] at ht
  rw [rieszRemainder_of_ne_one hχ]
  apply htransfer χ.character hy.1 hy.2 (Nat.floor_mono (hy.2.trans hcut)) hlog' ht
  simpa only [clippedSum_def, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using hclip

end TauCeti.PrimitiveDirichletCharacter
