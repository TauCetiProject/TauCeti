/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds

/-!
# The genus-count budgets for admissible theta-lift data

The standard-genus bound from counting bounded Gram data is `(1 + 2 c³)^(4 f n²)`,
where `f` counts infinite places and `c = 6 (d q₁) (f n)²`. We bound `c` and `f n²`
for ranks up to twice the final definite rank, so the genus count and the increase
under a congruence level can both be estimated at the prime-sum scale `x`.

The genus-count expression is that of `New.Space.card_stdClasses_le`, and its use at
these ranks is from `New.Data.card_stdClasses_le_exp_mul_log` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/New/UpperBound/Size).
-/

public section

open NumberField Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

private theorem cutoff_bounds (D : AdmissibleData P vacuumBound x) :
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

private theorem cutoff_large (D : AdmissibleData P vacuumBound x) : (10 ^ 12 : ℝ) ^ 4 ≤ x :=
  (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 4).trans D.cutoff_bounds

/-- The product of the quadratic conductor and cyclotomic order is at most `x^12`. -/
theorem conductor_le (D : AdmissibleData P vacuumBound x) :
    (P.d : ℝ) * P.q₁ (22 * D.e) ≤ (x : ℝ) ^ 12 := by
  apply P.d_mul_q₁_le_pow_twelve D.cutoff_bounds
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ D.e) D.length_mem.2 22
  have hsq : √(x : ℝ) ^ 22 = (x : ℝ) ^ 11 := calc
    _ = (√(x : ℝ) ^ 2) ^ 11 := (pow_mul _ 2 11)
    _ = _ := by rw [sq_sqrt (Nat.cast_nonneg x)]
  simpa only [← pow_mul', mul_pow, hsq] using h

/-- The number of infinite places of the cyclotomic host is at most `x^12`. -/
theorem host_place_count_le (D : AdmissibleData P vacuumBound x) :
    (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ) ≤ (x : ℝ) ^ 12 := by
  rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)), ZMod.card_units_eq_totient]
  calc
    _ ≤ (P.q₁ (22 * D.e) : ℝ) := by exact_mod_cast Nat.totient_le _
    _ ≤ (P.d : ℝ) * P.q₁ (22 * D.e) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast P.prime_d.one_lt.le)
    _ ≤ _ := D.conductor_le

private theorem twice_last_definite_rank_le (D : AdmissibleData P vacuumBound x) :
    let r := (3 : ℕ) ^ D.e'
    let m := (2 : ℕ) ^ D.e
    ((2 * (r + 1 - m + m * (5 * r + 1)) : ℕ) : ℝ) ≤ (x : ℝ) ^ 7 := by
  intro r m
  have hexp : 2 * exp 12 ≤ (x : ℝ) := calc
    _ = 2 * exp 1 ^ 12 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ 2 * 3 ^ 12 := by gcongr; exact exp_one_lt_d9.le.trans (by norm_num)
    _ ≤ (10 ^ 12 : ℝ) ^ 4 := by norm_num
    _ ≤ x := D.cutoff_large
  have hs : (x : ℝ) ^ (11 / 2 : ℝ) ≤ (x : ℝ) ^ 6 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ (10 ^ 12) ^ 4).trans D.cutoff_large)
      (by norm_num)
  have hr := (lastRank_mem_Icc (m := m) D.x_pos (by simpa [m] using D.length_mem.1)
    (by simpa [m] using D.length_mem.2) D.rank_mem.1 D.rank_mem.2).2
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 2 * exp 12 * (x : ℝ) ^ (11 / 2 : ℝ) := by rw [mul_assoc]; gcongr
    _ ≤ (x : ℝ) * (x : ℝ) ^ 6 := mul_le_mul hexp hs (by positivity) (by positivity)
    _ = (x : ℝ) ^ 7 := (pow_succ' (x : ℝ) 6).symm

/-- For rank at most twice the final definite rank, the number of infinite places times
rank squared is at most `x^26`. This controls the exponent both in the genus count and
in the index of a congruence level. -/
theorem place_count_mul_rank_sq_le (D : AdmissibleData P vacuumBound x) {n : ℕ}
    (hn : let r := (3 : ℕ) ^ D.e'
          let m := (2 : ℕ) ^ D.e
          n ≤ 2 * (r + 1 - m + m * (5 * r + 1))) :
    (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ) * (n : ℝ) ^ 2 ≤ (x : ℝ) ^ 26 := by
  have hn' := (Nat.cast_le (α := ℝ).mpr hn).trans D.twice_last_definite_rank_le
  calc
    _ ≤ (x : ℝ) ^ 12 * ((x : ℝ) ^ 7) ^ 2 := by gcongr; exact D.host_place_count_le
    _ = _ := by ring

/-- For the same range of ranks, the short-basis bound `6 (d q₁) (f n)²` used to bound
Gram data in the standard definite genus fits the scale `x^52`. -/
theorem short_basis_radius_le (D : AdmissibleData P vacuumBound x) {n : ℕ}
    (hn : let r := (3 : ℕ) ^ D.e'
          let m := (2 : ℕ) ^ D.e
          n ≤ 2 * (r + 1 - m + m * (5 * r + 1))) :
    let f := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
    6 * ((P.d : ℝ) * P.q₁ (22 * D.e)) * ((f : ℝ) * n) ^ 2 ≤ (x : ℝ) ^ 52 := by
  intro f
  have hn' := (Nat.cast_le (α := ℝ).mpr hn).trans D.twice_last_definite_rank_le
  have hf : (f : ℝ) ≤ (x : ℝ) ^ 12 := D.host_place_count_le
  have hx : (6 : ℝ) ≤ x := (by norm_num : (6 : ℝ) ≤ (10 ^ 12) ^ 4).trans D.cutoff_large
  have hx₂ : (6 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith only [hx]
  calc
    _ ≤ 6 * (x : ℝ) ^ 12 * ((x : ℝ) ^ 12 * (x : ℝ) ^ 7) ^ 2 := by
      gcongr
      exact D.conductor_le
    _ = 6 * (x : ℝ) ^ 50 := by ring
    _ ≤ (x : ℝ) ^ 2 * (x : ℝ) ^ 50 := mul_le_mul_of_nonneg_right hx₂ (by positivity)
    _ = (x : ℝ) ^ 52 := (pow_add (x : ℝ) 2 50).symm

end TauCeti.OneSidedBound.AdmissibleData
