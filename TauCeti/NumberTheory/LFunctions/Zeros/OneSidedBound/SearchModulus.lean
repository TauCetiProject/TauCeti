/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Polynomial bound for the prime-search modulus

The auxiliary progression modulus uses the power `a ^ (s + 6)` with fixed base `a = q₀ * d`.
A logarithmic upper bound on the tower exponent `s` then gives a polynomial bound at every
cutoff `x ≥ 2`. This permits prime searches uniform over powers of a fixed modulus without
requiring that the tower be constructed from the least admissible rank.

The modulus and target exponent are those of `New.Data.q₂_le` in
`grh/src/New/Reduction/Data/Sizes.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open Real

namespace TauCeti.OneSidedBound

/-- The prime-search modulus `a ^ (s + 6)` is at most `x ^ (33 * a)` whenever
`x > 1` and the tower exponent is at most `32 * log x`. The base `a` need not be positive. -/
theorem primeSearchModulus_le {a x s : ℕ} (hx : 1 < x)
    (hs : (s : ℝ) ≤ 32 * log (x : ℝ)) : a ^ (s + 6) ≤ x ^ (33 * a) := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simp
  have hx₂ : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by positivity
  have hlogx : (1 / 2 : ℝ) ≤ log (x : ℝ) := by
    simpa only [add_comm (2 : ℝ), sub_add_cancel] using one_half_le_log_two_add (sub_nonneg.mpr hx₂)
  -- Use the tangent bound at two to absorb the fixed six extra powers even at small cutoffs.
  have hloga : log (a : ℝ) ≤ a / 2 := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    exact ((div_le_iff₀ ha').mp (log_div_self_le_half ha'.le)).trans_eq (by ring)
  have hb : log ((a : ℝ) ^ (s + 6)) ≤ log ((x : ℝ) ^ (33 * a : ℕ)) := calc
    _ = (s + 6) * log (a : ℝ) := by simp [log_pow]
    _ ≤ (s + 6) * ((a : ℝ) / 2) := mul_le_mul_of_nonneg_left hloga (by positivity)
    _ ≤ (66 * log (x : ℝ)) * ((a : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = log ((x : ℝ) ^ (33 * a : ℕ)) := by rw [log_pow]; push_cast; ring
  exact_mod_cast (log_le_log_iff (by positivity) (pow_pos hx₀ _)).mp hb

/-- The progression modulus is at most `x ^ (33 * (P.q₀ * P.d))` at every integer cutoff
`x > 1` for which the tower exponent satisfies `s ≤ 32 log x`. -/
theorem Parameters.q₂_le (P : Parameters) {x s : ℕ} (hx : 1 < x)
    (hs : (s : ℝ) ≤ 32 * log (x : ℝ)) : P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) := by
  rw [P.q₂_def]
  exact primeSearchModulus_le hx hs

end TauCeti.OneSidedBound
