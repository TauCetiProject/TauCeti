/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Ranks

/-!
# The conductor bound for the cyclotomic host

The host over the imaginary quadratic field embeds in the rational cyclotomic field of
order `q₁(s) * d`. Bounding this product controls both the degree and the root discriminant
of the host, as used in the class-number estimate for denominators of theta lifts.

The scales follow `New.Data.q₁_le` and `New.Data.log_classNumber_le` in
`grh/src/New/Reduction/Data/Sizes.lean` of lsernau/grh-lean, commit `72fead1`.
-/

public section

open Real

namespace TauCeti.OneSidedBound.Parameters

/-- The cyclotomic level times the base discriminant fits into the upper scale `x^12`.
The dyadic bound follows from `m² ≤ 4x` and `2^s = m^22`. The short cutoff `x` needs only
a polynomial lower bound in the fixed parameters, not an exponential lower bound. -/
theorem d_mul_q₁_le_pow_twelve (P : Parameters) {s : ℕ} {x : ℝ}
    (hscale : (max (10 ^ 12) (max (P.q₀ : ℝ) P.d)) ^ 4 ≤ x)
    (hdyadic : (2 : ℝ) ^ s ≤ 2 ^ 22 * x ^ 11) : (P.d : ℝ) * P.q₁ s ≤ x ^ 12 := by
  have hmax : 0 ≤ max (10 ^ 12) (max (P.q₀ : ℝ) P.d) :=
    (by norm_num : (0 : ℝ) ≤ 10 ^ 12).trans (le_max_left _ _)
  have hx₀ : 0 ≤ x := (pow_nonneg hmax 4).trans hscale
  set A := x ^ (1 / 4 : ℝ)
  have hAx : A ^ 4 = x := by
    simpa only [A, one_div, Nat.cast_ofNat] using rpow_inv_natCast_pow hx₀ (n := 4) (by decide)
  have hA : max (10 ^ 12) (max (P.q₀ : ℝ) P.d) ≤ A :=
    (pow_le_pow_iff_left₀ hmax (rpow_nonneg hx₀ _) (by decide)).mp (hAx ▸ hscale)
  obtain ⟨hlarge, hq, hd⟩ := by simpa only [max_le_iff] using hA
  have hlog : 6 ≤ log x := by
    have h₂ : (2 ^ 12 : ℝ) ≤ x := hAx ▸
      ((by norm_num : (2 ^ 12 : ℝ) ≤ (10 ^ 12) ^ 4).trans
        (pow_le_pow_left₀ (by positivity) hlarge 4))
    have h := log_le_log (by positivity : 0 < (2 : ℝ) ^ 12) h₂
    rw [log_pow, Nat.cast_ofNat] at h
    have hlog₂ := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h, hlog₂, (by norm_num : (2 : ℝ)⁻¹ = 1 / 2)]
  have hternary : (l₀ s : ℝ) ≤ 81 * (s + 1) := by
    obtain rfl | hs₀ := Nat.eq_zero_or_pos s
    · norm_num [l₀_def]
    · exact_mod_cast (l₀_le hs₀.ne').trans (Nat.mul_le_mul_left 81 (Nat.le_succ s))
  have ht : (l₀ s : ℝ) ≤ (81 * 33 * 4) * A := by
    have h := log_le_rpow_div hx₀ (by norm_num : (0 : ℝ) < 1 / 4)
    linarith only [h, towerExponent_le hlog hdyadic, hternary, hlog]
  -- Pay for `q₀`, `d`, the ternary factor, and the numerical factor with one fourth root each.
  have hfactor : (3 * (81 * 33 * 4) * 2 ^ 22 : ℝ) ≤ A :=
    (by norm_num : (3 * (81 * 33 * 4) * 2 ^ 22 : ℝ) ≤ 10 ^ 12).trans hlarge
  push_cast [q₁_def, towerDeg_def]
  calc
    _ ≤ A * (A * (3 * ((81 * 33 * 4) * A) * (2 ^ 22 * x ^ 11))) := by gcongr
    _ = x ^ 11 * (A ^ 3 * (3 * (81 * 33 * 4) * 2 ^ 22)) := by ring
    _ ≤ x ^ 11 * (A ^ 3 * A) := by gcongr
    _ = x ^ 12 := by rw [← pow_succ A 3, hAx, ← pow_succ]

end TauCeti.OneSidedBound.Parameters
