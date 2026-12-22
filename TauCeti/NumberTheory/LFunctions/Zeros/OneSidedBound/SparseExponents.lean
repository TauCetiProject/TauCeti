/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import TauCeti.Combinatorics.Additive.ModularBehrend
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DigitBox.Basic

/-!
# Large sets of exponents for sparse places

To construct sparse sets of places in a cyclotomic tower, one takes powers of a unit of
order `2 ^ s` with exponents from a modular Behrend set. The exponents must avoid weighted
means with total weight at most `2 * l₀ s`, and the set must be large compared with
`towerDeg s = 3 * l₀ s * 2 ^ s`. The theorem `exists_large_sparse_exponents` specializes
`exists_large_modular_behrend_set` and uses `sparse_place_cardinality_factor_le` for the
tower-specific loss.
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
  have hbase' : ((2 * l₀ s : ℕ) : ℝ) ^ n ≤ W := by exact_mod_cast hbase
  have ho' : ((2 ^ s : ℕ) : ℝ) ≤ W ^ (n + 1) := by exact_mod_cast ho
  obtain ⟨S, hS, hcard, hmean⟩ := exists_large_modular_behrend_set hn.ne' hbase' ho'
  have hW : 0 ≤ W := (by positivity : 0 ≤ (2 * (l₀ s : ℝ)) ^ n).trans hbase
  have hsize : (3 * l₀ s * n * 2 ^ n : ℝ) ≤ W ^ 3 := sparse_place_cardinality_factor_le hbase
  refine ⟨S, hS, ?_, hmean⟩
  rw [towerDeg_def]
  push_cast
  calc
    3 * (l₀ s : ℝ) * 2 ^ s ≤ 3 * l₀ s * (#S * ((n : ℝ) * 2 ^ n * W ^ 3)) := by
      gcongr
      exact_mod_cast hcard
    _ = #S * ((3 * (l₀ s : ℝ) * n * 2 ^ n) * W ^ 3) := by ring
    _ ≤ #S * (W ^ 3 * W ^ 3) := by gcongr
    _ = #S * W ^ 6 := by rw [← pow_add]

end TauCeti.OneSidedBound
