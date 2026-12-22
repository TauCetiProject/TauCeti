/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes.Finite
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# The prime number theorem for the good primes of an elliptic curve

Since an elliptic curve over `ℚ` has only finitely many bad primes
(`WeierstrassCurve.exists_primeCounting_le_card_goodReductionPrimes_add`), the prime number theorem
`π(x) ~ x / log x` (`Nat.isEquivalent_primeCounting`) passes to the good primes: their number up to
`x` is `x / log x + o(x / log x)`. This is the normalization of the averages over the good primes
in the Sato–Tate theorem.

## Main results

* `WeierstrassCurve.tendsto_card_goodReductionPrimes_mul_log_div`: the number of good primes up to
  `x` is asymptotic to `x / log x`.
-/

public section

open Filter Finset
open scoped Topology

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **The prime number theorem for the good primes** of an elliptic curve over `ℚ`: their number
up to `x` is `x / log x + o(x / log x)`, since only finitely many primes are bad. -/
theorem tendsto_card_goodReductionPrimes_mul_log_div :
    Tendsto (fun x : ℕ ↦ (#(E.goodReductionPrimes x) : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  obtain ⟨B, hB⟩ := E.exists_primeCounting_le_card_goodReductionPrimes_add
  -- the prime number theorem along the natural numbers
  have hπ : Tendsto (fun x : ℕ ↦ (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
    refine (h.comp tendsto_natCast_atTop_atTop).congr fun x ↦ ?_
    simp [div_div_eq_mul_div]
  -- the at most `B` bad primes up to `x` are negligible
  have hbad : Tendsto (fun x : ℕ ↦ ((Nat.primeCounting x : ℝ) - #(E.goodReductionPrimes x)) *
      Real.log x / x) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℕ ↦ (B : ℝ) * (Real.log x / x)) atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (B : ℝ)
    refine squeeze_zero' ?_ ?_ hlog
    · refine .of_forall fun x ↦ ?_
      have : (#(E.goodReductionPrimes x) : ℝ) ≤ Nat.primeCounting x := by
        exact_mod_cast E.card_goodReductionPrimes_le_primeCounting x
      have : (0 : ℝ) ≤ Nat.primeCounting x - #(E.goodReductionPrimes x) := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hl : 0 ≤ Real.log x / x := div_nonneg (Real.log_nonneg (by exact_mod_cast hx))
        (Nat.cast_nonneg _)
      have : (Nat.primeCounting x : ℝ) - #(E.goodReductionPrimes x) ≤ B := by
        rw [sub_le_iff_le_add']
        exact_mod_cast hB x
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right this hl
  refine (sub_zero (1 : ℝ) ▸ hπ.sub hbad).congr fun x ↦ ?_
  ring

end WeierstrassCurve
