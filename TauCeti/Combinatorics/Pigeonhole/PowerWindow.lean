/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Pigeonhole.Scales

/-!
# A power window avoiding a finite set

The additive pigeonhole on scales, applied to logarithms, selects a single interval
`[Y, Y²]` throughout which every exceptional value lies outside `(x ^ (1 / B), x]`.
Equivalently, for positive exceptional values `e`, no `log e` lies in `(log x / B, log x]`.
For instance, applying the lemma to the values `e ^ (1 / κ)` of finitely many positive `e`,
with `κ > 0`, gives that each such `e` satisfies `x ^ κ < e` or `e ≤ x ^ (κ / B)`.
-/

public section

open Real Set

namespace Finset

/-- Some window `[Y, Y²]` avoids the finite exceptional set `T` in the sense that every
`x` in the window separates each `e ∈ T` into `x < e` or `e ≤ x ^ (1 / B)`. -/
theorem exists_forall_mem_Icc_lt_or_le_rpow (T : Finset ℝ) {X B : ℝ} (hX : 1 ≤ X)
    (hB : 1 ≤ 2 * B) :
    ∃ Y ∈ Set.Icc (X ^ (1 / (2 ^ (T.card + 2) * B ^ T.card) : ℝ)) (X ^ (1 / 2 : ℝ)),
      ∀ x ∈ Set.Icc Y (Y ^ 2), ∀ e ∈ T, x < e ∨ e ≤ x ^ (1 / B) := by
  classical
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hB₀ : 0 < B := by linarith
  obtain ⟨y, hy, hgap⟩ := (T.image log).exists_mem_Icc_forall_two_mul_lt_or_mul_le hB
    (log_nonneg hX) card_image_le
  refine ⟨exp y, ?_, ?_⟩
  · simpa only [Set.mem_Icc, rpow_def_of_pos hX₀, mul_one_div, exp_le_exp] using hy
  · intro x hx e he
    have hx₀ : 0 < x := (exp_pos y).trans_le hx.1
    by_cases he₀ : 0 < e
    · rcases hgap (log e) (mem_image_of_mem log he) with h | h
      · left
        apply (log_lt_log_iff hx₀ he₀).mp
        have hx' := log_le_log hx₀ hx.2
        rw [log_pow, log_exp, Nat.cast_ofNat] at hx'
        exact hx'.trans_lt h
      · right
        apply (log_le_log_iff he₀ (rpow_pos_of_pos hx₀ _)).mp
        rw [log_rpow hx₀, one_div_mul_eq_div, le_div_iff₀ hB₀, mul_comm]
        exact h.trans (by simpa only [log_exp] using log_le_log (exp_pos y) hx.1)
    · exact Or.inr ((le_of_not_gt he₀).trans (rpow_pos_of_pos hx₀ _).le)

/-- With at most `R` exceptional values, a single window makes each exceptional value at most
`x ^ κ` satisfy the cutoff `x ^ (κ / B)` at every scale `x` in the window. For `B > 1`,
this gives a smaller cutoff. -/
theorem exists_forall_mem_Icc_lt_rpow_or_le_rpow (T : Finset ℝ) {R : ℕ} (hT : T.card ≤ R)
    {X B κ : ℝ} (hX : 1 ≤ X) (hB : 1 ≤ 2 * B) (hκ : 0 ≤ κ) :
    ∃ Y ∈ Set.Icc (X ^ (1 / (4 * (2 * B) ^ R) : ℝ)) (X ^ (1 / 2 : ℝ)),
      ∀ x ∈ Set.Icc Y (Y ^ 2), ∀ e ∈ T, x ^ κ < e ∨ e ≤ x ^ (κ / B) := by
  classical
  let U := T.image fun e ↦ e ^ κ⁻¹
  obtain ⟨Y, hY, hsep⟩ := U.exists_forall_mem_Icc_lt_or_le_rpow hX hB
  have hden : (2 : ℝ) ^ (U.card + 2) * B ^ U.card = 4 * (2 * B) ^ U.card := by
    rw [pow_add, mul_pow]
    ring
  have hY₀ : X ^ (1 / (4 * (2 * B) ^ U.card) : ℝ) ≤ Y := hden ▸ hY.1
  have hd : (4 : ℝ) * (2 * B) ^ U.card ≤ 4 * (2 * B) ^ R :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (card_image_le.trans hT)) (by norm_num)
  have hY₁ : 1 ≤ Y := (one_le_rpow hX (by positivity)).trans hY₀
  refine ⟨Y, ⟨?_, hY.2⟩, ?_⟩
  · exact (rpow_le_rpow_of_exponent_le hX
      (one_div_le_one_div_of_le (by positivity) hd)).trans hY₀
  intro x hx e he
  have hx₀ : 0 ≤ x := zero_le_one.trans (hY₁.trans hx.1)
  rcases hκ.eq_or_lt with rfl | hκ
  · simpa only [rpow_zero, zero_div] using (lt_or_ge (1 : ℝ) e)
  by_cases he₀ : 0 ≤ e
  · rcases hsep x hx _ (mem_image_of_mem (fun e : ℝ ↦ e ^ κ⁻¹) he) with h | h
    · exact Or.inl (by simpa only [rpow_inv_rpow he₀ hκ.ne'] using rpow_lt_rpow hx₀ h hκ)
    · right
      have h' := rpow_le_rpow (rpow_nonneg he₀ _) h hκ.le
      rwa [rpow_inv_rpow he₀ hκ.ne', ← rpow_mul hx₀, one_div_mul_eq_div] at h'
  · exact Or.inr ((le_of_not_ge he₀).trans (rpow_nonneg hx₀ _))

end Finset
