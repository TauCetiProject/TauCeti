/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import TauCeti.Combinatorics.Additive.NoRelation
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DigitBox.Basic

/-!
# Large sets of exponents for sparse places

To construct sparse sets of places in a cyclotomic tower, one takes powers of a unit of
order `2 ^ s` with exponents from a modular Behrend set. The exponents must avoid weighted
means with total weight at most `2 * l₀ s`, and the set must be large compared with
`towerDeg s = 3 * l₀ s * 2 ^ s`. The theorem `exists_large_sparse_exponents` uses
`exists_sparse_place_digit_bound` for the cardinality budget when the scale fits.
-/

public section

open Finset

namespace TauCeti.OneSidedBound

/-- At tower exponent `s`, there is a set of exponents below `2 ^ s` with cardinality at least
`towerDeg s / W ^ 6`, avoiding all nontrivial modular weighted means with positive weights
of sum at most `2 * l₀ s`. -/
theorem exists_large_sparse_exponents {s n : ℕ} {W : ℝ} (hn : 0 < n)
    (ho : (2 : ℝ) ^ s ≤ W ^ (n + 1)) (hbase : (2 * (l₀ s : ℝ)) ^ n ≤ W) :
    ∃ S : Finset ℕ, (∀ e ∈ S, e < 2 ^ s) ∧ (towerDeg s : ℝ) ≤ #S * W ^ 6 ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ e₃ ∈ S, ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 2 * l₀ s →
        (a + b) * e₂ ≡ a * e₁ + b * e₃ [MOD 2 ^ s] → e₁ = e₂ ∧ e₂ = e₃ := by
  have hL : 0 < l₀ s := by rw [l₀_def]; positivity
  by_cases hW : W ≤ (2 : ℝ) ^ s
  · have hmod : (2 * l₀ s) ^ n ≤ 2 ^ s := by exact_mod_cast hbase.trans hW
    obtain ⟨H, _, hfit, hbudget, _⟩ := exists_sparse_place_digit_bound hn hmod ho hbase
    obtain ⟨S, hS, hcard, hmean⟩ :=
      exists_eq_and_eq_of_add_mul_modEq (n := n) (H := H) (L := 2 * l₀ s) (by omega) hfit
    refine ⟨S, hS, hbudget.trans ?_, hmean⟩
    push_cast at hcard
    gcongr
  · have hL' : (1 : ℝ) ≤ l₀ s := by exact_mod_cast hL
    have hLW : (2 : ℝ) * l₀ s ≤ W := (le_self_pow₀ (by linarith) hn.ne').trans hbase
    have hW₁ : 1 ≤ W := by linarith
    have hC : (3 : ℝ) * l₀ s ≤ W ^ 2 :=
      (by nlinarith : (3 : ℝ) * l₀ s ≤ (2 * l₀ s) ^ 2).trans (by gcongr)
    refine ⟨{0}, by simp, ?_, by simp⟩
    simpa [towerDeg_def] using (calc
      3 * (l₀ s : ℝ) * 2 ^ s ≤ W ^ 2 * W := by gcongr; exact (not_le.mp hW).le
      _ = W ^ 3 := (pow_succ W 2).symm
      _ ≤ W ^ 6 := pow_le_pow_right₀ hW₁ (by decide))

end TauCeti.OneSidedBound
