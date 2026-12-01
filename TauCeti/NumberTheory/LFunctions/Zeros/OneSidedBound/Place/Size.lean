/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ClassNumber
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscr

/-!
# Sizes of the cyclotomic host at admissible cutoffs

The dyadic part of the cyclotomic level is fixed by the chain length. The scale separation
absorbs the other factors of the level, giving upper bounds for the number of infinite
places and the root discriminant of the actual host. Together these bound its class number,
which enters the prime-weighted cost of clearing denominators of the lifts.

The sizes are those of `New.Data.q₁_le` and `New.Data.log_classNumber_le` in
[`New/Reduction/Data/Sizes.lean` of lsernau/grh-lean][short-proof]. The class-number estimate
uses the logarithmic bound for a number field in terms of its places and root discriminant.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Sizes.lean
-/

public section

open NumberField Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The short cutoff absorbs the fixed parameters needed in the host conductor bound. -/
theorem max_param_pow_four_le_cutoff (D : AdmissibleData P vacuumBound x) :
    (max (10 ^ 12) (max (P.q₀ : ℝ) P.d)) ^ 4 ≤ (x : ℝ) := by
  have hC := P.max_le_constantBound vacuumBound
  have h64 : 64 ≤ P.constantBound vacuumBound := (le_max_left _ _).trans hC
  have hL := P.constantBound_le_log vacuumBound D.constant_le
  have hloglog := log_le_self (log_natCast_nonneg D.b)
  have hlarge : (10 ^ 12 : ℝ) ≤ log (D.b : ℝ) := by
    linarith only [D.constant_le, h64, hloglog]
  have hparams : max (P.q₀ : ℝ) P.d ≤ log (D.b : ℝ) := by
    rw [max_comm (P.q₀ : ℝ) P.d]
    exact (le_max_right _ _).trans (hC.trans hL)
  exact (pow_le_pow_left₀ (by positivity) (max_le hlarge hparams) 4).trans
    ((pow_le_pow_right₀ (by linarith only [h64, hL]) (by decide : 4 ≤ 100)).trans D.log_b_pow_le)

private theorem two_pow_towerExponent_le : (2 : ℝ) ^ (22 * D.e) ≤ 2 ^ 22 * (x : ℝ) ^ 11 := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ D.e) D.length_mem.2 22
  have hsq : √(x : ℝ) ^ 22 = (x : ℝ) ^ 11 := calc
    _ = (√(x : ℝ) ^ 2) ^ 11 := pow_mul _ 2 11
    _ = _ := by rw [sq_sqrt (Nat.cast_nonneg x)]
  simpa only [← pow_mul', mul_pow, hsq] using h

/-- The order of the rational cyclotomic field containing the host is at most `x^12`. -/
theorem d_mul_q₁_le_pow_twelve : (P.d : ℝ) * P.q₁ (22 * D.e) ≤ (x : ℝ) ^ 12 :=
  P.d_mul_q₁_le_pow_twelve D.max_param_pow_four_le_cutoff D.two_pow_towerExponent_le

/-- The infinite places of the host are counted by the units modulo the tower level,
so their number is at most `x^12`. -/
theorem card_infinitePlace_hostField_le :
    Fintype.card (InfinitePlace (P.hostField (22 * D.e))) ≤ x ^ 12 := by
  rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)), ZMod.card_units_eq_totient]
  calc
    _ ≤ P.q₁ (22 * D.e) := Nat.totient_le _
    _ ≤ P.d * P.q₁ (22 * D.e) := Nat.le_mul_of_pos_left _ P.prime_d.pos
    _ ≤ x ^ 12 := by exact_mod_cast D.d_mul_q₁_le_pow_twelve

/-- The host's root discriminant is between `x^11` and `x^12`. The dyadic cyclotomic
subfield supplies the lower bound. -/
theorem rootDiscr_hostField_mem_Icc :
    rootDiscr (P.hostField (22 * D.e)) ∈ Set.Icc ((x : ℝ) ^ 11) ((x : ℝ) ^ 12) := by
  have hx : x ≤ ((2 : ℕ) ^ D.e) ^ 2 := by
    have h := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
    rw [sq_sqrt (Nat.cast_nonneg x)] at h
    exact_mod_cast h
  have hbase : (discr P.baseField).natAbs = P.d := by
    rw [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨P.pow_le_rootDiscr (P.isPrimitiveRoot_hostRoot _) hx ?_,
    P.rootDiscr_le_pow_twelve P.baseField _ hbase D.max_param_pow_four_le_cutoff
      D.two_pow_towerExponent_le⟩
  rw [← pow_mul']

/-- The logarithmic class number of the cyclotomic host of an admissible datum is at most `x^30`. -/
theorem log_classNumber_le_hostField :
    log (classNumber (P.hostField (22 * D.e))) ≤ (x : ℝ) ^ 30 :=
  OneSidedBound.log_classNumber_le _ D.card_infinitePlace_hostField_le
    D.rootDiscr_hostField_mem_Icc.2

end TauCeti.OneSidedBound.AdmissibleData
