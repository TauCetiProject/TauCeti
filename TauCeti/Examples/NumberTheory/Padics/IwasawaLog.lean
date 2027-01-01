/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.IwasawaLog
import Mathlib.NumberTheory.Padics.Complex
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.NumberTheory.Padics.Exp.Disc
import TauCeti.RingTheory.PowerSeries.Convergence
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# Normalization of the Iwasawa logarithm

Over `ℚ_[3]`, the normalized logarithm takes the same value at `63` and `7`. A branch with
value `a` at `3` adds `2a` to that value. Over `ℚ_[2]`, the series sums to zero at `-1`, and
`log 3 = log (-3)` has norm `1 / 4`. At the prime itself the series diverges for every prime.

## References

* H. Furusho, *p-adic multiple zeta values I*, §2.1, for the branch convention on `ℂ_[p]`.
-/

open NormedSpace

namespace TauCeti.Examples.IwasawaLog

variable {p : ℕ} [Fact p.Prime]

example (k : ℤ) : localIwasawaLog p ℚ_[p] ((p : ℚ_[p]) ^ k) = 0 := by
  have h := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padic p)
  rw [h.map_zpow natCast_p_ne_zero, h.map_p, mul_zero]

example {L : ℚ_[p] → ℚ_[p]} (h : L p ≠ 0) : ¬IsIwasawaLog p L :=
  fun hL ↦ h hL.map_p

example {L : ℂ_[p] → ℂ_[p]} (h : L 0 ≠ 0) : ¬IsIwasawaLog p L :=
  fun hL ↦ h hL.map_zero

/-- For a branch of the logarithm on `ℚ_[3]`, the factorization `63 = 3 ^ 2 * 7` contributes
twice the value at `3` in addition to the normalized logarithm of `7`. -/
public theorem apply_sixty_three_eq_of_map_mul {L : ℚ_[3] → ℚ_[3]}
    (hm : ∀ {x y : ℚ_[3]}, x ≠ 0 → y ≠ 0 → L (x * y) = L x + L y)
    (hs : ∀ {z : ℚ_[3]}, ‖z‖ < 1 → L (1 + z) = log (1 + z)) :
    L 63 = 2 * L 3 + localIwasawaLog 3 ℚ_[3] 7 := by
  have h := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padic 3)
  have he : (63 : ℚ_[3]) ^ 1 * (↑(3 : ℕ) : ℚ_[3]) ^ (-(2 : ℤ)) = 7 := by norm_num
  have h7 : ‖(7 : ℚ_[3]) - 1‖ < 1 := by
    have h₆ : (7 : ℚ_[3]) - 1 = ↑(6 : ℕ) := by norm_num
    rw [h₆]
    exact Padic.norm_natCast_lt_one_iff.mpr (by decide)
  have hu := (congrArg (fun x ↦ ‖x - 1‖) he).trans_lt h7
  have h63 := h.natCast_mul_eq_of_map_mul hm hs (by norm_num : (63 : ℚ_[3]) ≠ 0) hu
  rw [localIwasawaLog_eq one_pos hu, he] at h63
  rw [h.map_of_norm_sub_one_lt_one h7, add_comm]
  simpa using h63

example : localIwasawaLog 3 ℚ_[3] 63 = localIwasawaLog 3 ℚ_[3] 7 := by
  have h := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padic 3)
  have hp : localIwasawaLog 3 ℚ_[3] 3 = 0 := by simpa using h.map_p
  simpa only [hp, mul_zero, zero_add] using apply_sixty_three_eq_of_map_mul h.map_mul h.map_one_add

-- The series at −1 converges to zero even at the prime two.
example : HasSum (fun n : ℕ ↦ ((-1 : ℚ_[2]) ^ (n + 1) / n) * (-2) ^ n) 0 := by
  have h := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padic 2)
  have he : (-1 : ℚ_[2]) - 1 = -2 := by norm_num
  have hneg : ‖(-1 : ℚ_[2]) - 1‖ < 1 := by simpa [he] using Padic.norm_p_lt_one (p := 2)
  have hs := hasSum_log_of_norm_sub_one_lt_one ℚ_[2] hneg
  rw [← h.map_of_norm_sub_one_lt_one hneg, h.map_neg_eq_map, h.map_one] at hs
  simpa only [smul_eq_mul, he] using hs

example : ‖localIwasawaLog 2 ℚ_[2] 3‖ = 1 / 4 := by
  have h := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padic 2)
  have he : (-3 : ℚ_[2]) - 1 = -(2 ^ 2) := by norm_num
  have h4 : ‖(-3 : ℚ_[2]) - 1‖ < amiceRadius 2 0 := by
    simpa [he] using norm_p_pow_lt_amiceRadius_zero (p := 2) (i := 2) (by decide)
  rw [← h.map_neg_eq_map, h.map_of_norm_sub_one_lt_one (h4.trans (amiceRadius_lt_one 0)),
    norm_log_of_norm_sub_one_lt h4, he, norm_neg, norm_pow]
  have h2 : ‖(2 : ℚ_[2])‖ = 1 / 2 := by simpa using Padic.norm_p (p := 2)
  norm_num [h2]

-- At the prime itself the local series diverges, even though the global value is zero.
example : ¬Summable (fun n : ℕ ↦ ((-1 : ℚ_[p]) ^ (n + 1) / n) * (p - 1 : ℚ_[p]) ^ n) := by
  intro hs
  have h : ‖(p : ℚ_[p]) - 1‖ = 1 := (norm_sub_rev _ _).trans
    (norm_one_sub_of_norm_lt_one Padic.norm_p_lt_one)
  apply lt_irrefl (1 : ℝ)
  apply (PowerSeries.isRestricted_log_iff (p := p) (K := ℚ_[p]) zero_le_one).mp
  rw [← h]
  apply PowerSeries.isRestricted_norm_of_summable
  simpa only [PowerSeries.coeff_log_eq_neg_one_pow_div, smul_eq_mul] using hs

end TauCeti.Examples.IwasawaLog
