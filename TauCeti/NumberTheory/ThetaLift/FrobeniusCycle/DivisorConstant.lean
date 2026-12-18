/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic

import Mathlib.Data.Nat.Log

/-!
# The divisor constant of a Frobenius cycle

In the edge Hecke colength bound, the two end determinants together cost at most one
`divisorConstant` per coordinate in powers of `p`: each is bounded in powers of a square
root of `p`. The middle map costs at most twice `divisorConstant` from the pairing
congruence, apart from the separate term for the extra generators.

For the split at `r = ⌈log_p m⌉`, where `m` is the number of lifts, the two terms after the
prefactor `N a` are each at most `1 / (m p)` when `m > 1` and `m r² ≤ k`. Under these
conditions, a cycle with `2ℓ` letters has `3 * divisorConstant` at most `12 a ℓ / (m p)`
at degree `a`.

The normalization and estimate follow `New.FrobeniusCycle.divisorConstant` and
`New.Data.three_mul_divisorConstant_le` in lsernau/grh-lean at
`72fead102f663d5c7a407964a13dc0cf9d977207`
(`grh/src/New/UpperBound/ElementaryDivisors/Depth.lean` and
`grh/src/New/UpperBound/Divisibility/MarkOperator.lean`). The colength decomposition is
from `New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction` in
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean` at the same commit.
-/

public section

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N : ℕ}

/-- The divisor constant for `N` letters of degree `a` with `k` variables per letter, split
at `r`. Here `P` is the power of the cycle's Frobenius congruences. -/
noncomputable def divisorConstant (T : FrobeniusCycle W R N) (k a r : ℕ) : ℝ :=
  N * a * (1 / (T.P : ℝ) ^ (2 * r) + (r : ℝ) ^ 2 / (k * (T.P : ℝ)))

/-- The formula for the divisor constant in terms of the cycle power. -/
theorem divisorConstant_def (T : FrobeniusCycle W R N) (k a r : ℕ) :
    T.divisorConstant k a r =
      N * a * (1 / (T.P : ℝ) ^ (2 * r) + (r : ℝ) ^ 2 / (k * (T.P : ℝ))) := (rfl)

/-- The divisor constant depends only on the cycle power, so postcomposing the letter maps with
a ring homomorphism leaves it unchanged. -/
@[simp] theorem map_divisorConstant (T : FrobeniusCycle W R N) {S : Type*} [CommRing S]
    (f : R →+* S) (k a r : ℕ) : (T.map f).divisorConstant k a r = T.divisorConstant k a r := by
  simp only [divisorConstant_def, map_P]

/-- The divisor constant vanishes in degree zero. -/
@[simp] theorem divisorConstant_degree_zero (T : FrobeniusCycle W R N) (k r : ℕ) :
    T.divisorConstant k 0 r = 0 := by simp [divisorConstant_def]

/-- The divisor constant is nonnegative, including in degree zero. -/
theorem divisorConstant_nonneg (T : FrobeniusCycle W R N) (k a r : ℕ) :
    0 ≤ T.divisorConstant k a r := by rw [divisorConstant_def]; positivity

/-- At the ceiling-log split, three times the divisor constant is at most `6 N a / (m p)`.
The factor `3` budgets one copy for the two end determinants together and two for the
pairing congruence in the edge Hecke colength estimate. The rank need only satisfy `m r² ≤ k`,
and there is no upper bound on the Frobenius exponent. -/
theorem three_mul_divisorConstant_le (T : FrobeniusCycle W R N) {k m : ℕ} (a : ℕ)
    (hm : 1 < m) (hk : m * (Nat.clog T.p m) ^ 2 ≤ k) :
    3 * T.divisorConstant k a (Nat.clog T.p m) ≤ 6 * N * a / (m * (T.p : ℝ)) := by
  set r := Nat.clog T.p m with hr_def
  have hmpr : m ≤ T.p ^ r := by rw [hr_def]; exact Nat.le_pow_clog T.prime.one_lt m
  have hr : 0 < r := by rw [hr_def]; exact Nat.clog_pos T.prime.one_lt hm
  have hmp : (m : ℝ) * T.p ≤ (T.P : ℝ) ^ (2 * r) := by
    exact_mod_cast calc
      m * T.p ≤ T.P ^ r * T.P ^ r :=
        Nat.mul_le_mul (hmpr.trans (Nat.pow_le_pow_left T.p_le_P _))
          (T.p_le_P.trans (Nat.le_self_pow hr.ne' _))
      _ = T.P ^ (2 * r) := by rw [two_mul, pow_add]
  have hp : (0 : ℝ) < T.p := by exact_mod_cast T.prime.pos
  have hpP : (T.p : ℝ) ≤ T.P := by exact_mod_cast T.p_le_P
  have hP := hp.trans_le hpP
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk₀ : (0 : ℝ) < k := by
    exact_mod_cast (Nat.mul_pos (by omega) (pow_pos hr 2)).trans_le hk
  have hsmall : (r : ℝ) ^ 2 / (k * (T.P : ℝ)) ≤ 1 / (m * (T.p : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos hm₀ hp)).2
    have h₁ : (m : ℝ) * (r : ℝ) ^ 2 ≤ k := by exact_mod_cast hk
    simp only [one_mul]
    calc
      _ = (m : ℝ) * (r : ℝ) ^ 2 * T.p := by ring
      _ ≤ _ := by gcongr
  have hlarge : 1 / (T.P : ℝ) ^ (2 * r) ≤ 1 / (m * (T.p : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hm₀ hp) hmp
  rw [divisorConstant_def]
  calc
    _ ≤ 3 * (N * a * (1 / (m * (T.p : ℝ)) + 1 / (m * (T.p : ℝ)))) := by
      gcongr
    _ = _ := by ring

/-- If `2 ≤ x`, `1 < m`, `m ^ 2 ≤ 4 * x` and `x ^ 5 ≤ r₀`, the source rank
`k = r₀ + 1 - m` satisfies `m * (Nat.clog T.p m) ^ 2 ≤ k`, so the ceiling-log divisor
bound applies at this rank. -/
theorem three_mul_divisorConstant_le_of_rank_bounds (T : FrobeniusCycle W R N)
    {x m r₀ : ℕ} (a : ℕ) (hx : 2 ≤ x) (hm : 1 < m)
    (hmx : m ^ 2 ≤ 4 * x) (hrx : x ^ 5 ≤ r₀) :
    3 * T.divisorConstant (r₀ + 1 - m) a (Nat.clog T.p m) ≤ 6 * N * a / (m * (T.p : ℝ)) := by
  have hmx' : m ≤ x := by
    by_contra! h
    have hs : (x + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) _
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have h₁ : ((x : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by exact_mod_cast hs
    have h₂ : (m : ℝ) ^ 2 ≤ 4 * (x : ℝ) := by exact_mod_cast hmx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hx')]
  have hlog : Nat.clog T.p m ≤ m := Nat.clog_le_of_le_pow
    (m.lt_two_pow_self.le.trans (Nat.pow_le_pow_left T.prime.two_le _))
  apply T.three_mul_divisorConstant_le a hm
  have hcost : m * Nat.clog T.p m ^ 2 + m ≤ r₀ := calc
    _ ≤ x * x ^ 2 + x := by gcongr; exact hlog.trans hmx'
    _ ≤ x ^ 5 := by
      have hx₂ : 2 ≤ x ^ 2 := hx.trans (Nat.le_self_pow (by decide) x)
      nlinarith only [Nat.le_self_pow (by decide : 3 ≠ 0) x, Nat.mul_le_mul_left (x ^ 3) hx₂]
    _ ≤ r₀ := hrx
  omega

end TauCeti.FrobeniusCycle
