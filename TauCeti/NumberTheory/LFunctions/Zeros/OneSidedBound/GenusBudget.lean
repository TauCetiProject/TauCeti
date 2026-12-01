/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Size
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

private theorem cutoff_large (D : AdmissibleData P vacuumBound x) : (10 ^ 12 : ℝ) ^ 4 ≤ x :=
  (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 4).trans D.max_param_pow_four_le_cutoff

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
    _ ≤ (x : ℝ) ^ 12 * ((x : ℝ) ^ 7) ^ 2 := by
      gcongr
      exact_mod_cast D.card_infinitePlace_hostField_le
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
  have hf : (f : ℝ) ≤ (x : ℝ) ^ 12 := by exact_mod_cast D.card_infinitePlace_hostField_le
  have hx : (6 : ℝ) ≤ x := (by norm_num : (6 : ℝ) ≤ (10 ^ 12) ^ 4).trans D.cutoff_large
  have hx₂ : (6 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith only [hx]
  calc
    _ ≤ 6 * (x : ℝ) ^ 12 * ((x : ℝ) ^ 12 * (x : ℝ) ^ 7) ^ 2 := by
      gcongr
      exact D.d_mul_q₁_le_pow_twelve
    _ = 6 * (x : ℝ) ^ 50 := by ring
    _ ≤ (x : ℝ) ^ 2 * (x : ℝ) ^ 50 := mul_le_mul_of_nonneg_right hx₂ (by positivity)
    _ = (x : ℝ) ^ 52 := (pow_add (x : ℝ) 2 50).symm

end TauCeti.OneSidedBound.AdmissibleData
