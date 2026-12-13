/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula
import TauCeti.NumberTheory.Height.NumberField

/-!
# Constant families of equal Weil height with different height bounds

The absolute logarithmic Weil height is invariant under inversion. For a positive rational
number `q`, however, the least height bound for the constant family is `-log q`, which changes
sign under inversion. The two bounds can lie on opposite sides of any given threshold, even
among rationals of arbitrarily large Weil height.
-/

public section

open NumberField

namespace TauCeti.PrimePadicIso

/-- For a fixed family bound `c`, positive integers satisfying it have unbounded Weil height,
even if we require their reciprocals to fail the bound. -/
theorem exists_nat_heightLe_and_not_heightLe_inv (B c : ℝ) :
    ∃ n : ℕ, 0 < n ∧ B < absLogHeight₁ (n : ℚ) ∧
      HeightLe (fun _ ↦ (n : ℂ)) c ∧ ¬ HeightLe (fun _ ↦ (n : ℂ)⁻¹) c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (max B |c|))
  have hn₀ : (0 : ℝ) < n := (Real.exp_pos _).trans hn
  have hq : (0 : ℚ) < n := by exact_mod_cast hn₀
  obtain ⟨hB, hc⟩ := max_lt_iff.mp ((Real.lt_log_iff_exp_lt hn₀).mpr hn)
  have hnat := heightLe_ratCast_iff hq.ne' (c := c)
  have hinv := heightLe_ratCast_iff (inv_ne_zero hq.ne') (c := c)
  simp only [Rat.cast_inv, Rat.cast_natCast, abs_inv, Nat.abs_cast, Real.log_inv,
    neg_le_neg_iff] at hnat hinv
  exact ⟨n, by exact_mod_cast hn₀, by rwa [absLogHeight₁_natCast],
    hnat.mpr ((neg_le_abs c).trans hc.le), hinv.not.mpr ((le_abs_self c).trans_lt hc).not_ge⟩

/-- No set of Weil heights characterizes the constant families of height at most `c`,
even on the positive rationals of Weil height greater than `B`. -/
theorem not_exists_heightLe_iff_absLogHeight₁_mem (B c : ℝ) :
    ¬ ∃ S : Set ℝ, ∀ q : ℚ, 0 < q → B < absLogHeight₁ q →
      (HeightLe (fun _ ↦ (q : ℂ)) c ↔ absLogHeight₁ q ∈ S) := by
  rintro ⟨S, hS⟩
  obtain ⟨n, hn, hB, h, hinv⟩ := exists_nat_heightLe_and_not_heightLe_inv B c
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  have h₁ := hS n hq hB
  have h₂ := hS (n : ℚ)⁻¹ (inv_pos.mpr hq) (by rwa [absLogHeight₁_inv])
  simp only [Rat.cast_inv, Rat.cast_natCast, absLogHeight₁_inv] at h₁ h₂
  exact hinv (h₂.mpr (h₁.mp h))

end TauCeti.PrimePadicIso
