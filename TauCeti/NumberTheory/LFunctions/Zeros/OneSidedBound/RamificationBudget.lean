/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant

/-!
# Level budget for the ramified source of a theta lift

At the selected level `N`, each cyclic ramification condition costs at most a fraction
`1 / (N - 1)` of the source dimension. There are as many conditions as infinite places
of the cyclotomic host. The lower endpoint for `N` and the divisibility of the large cutoff
by the cyclotomic order make their total cost at most `b⁻⁸` of the source dimension.

The level comparison and ramification budget are from `New.Data.levelPrime_mem_Ioo` and
`New.Data.enough_forms` in [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open NumberField Real Set
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The cutoff is large enough for the lower level comparison and to make the chain
length exceed nine. -/
private theorem sixty_four_le_log_b (D : AdmissibleData P vacuumBound x) :
    64 ≤ log (D.b : ℝ) :=
  ((le_max_left _ _).trans (P.max_le_constantBound vacuumBound)).trans
    (P.constantBound_le_log vacuumBound D.constant_le)

/-- The logarithm of the selected level dominates the chain length times `log b`. -/
private theorem chainLength_mul_log_b_le_log_level (D : AdmissibleData P vacuumBound x) :
    (2 : ℝ) ^ D.e * log (D.b : ℝ) ≤ log (D.N : ℝ) := by
  have hlog := sixty_four_le_log_b D
  have hbπ : 2 * π ≤ (D.b : ℝ) := by
    linarith [pi_lt_four, log_le_self (Nat.cast_nonneg (α := ℝ) D.b)]
  have hx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans D.pow_x_le_x₁
  have hq : P.q₁ (22 * D.e) * P.d ≤ D.b := by
    have hd : P.d ≤ D.x₁ := by
      have hdlog : (P.d : ℝ) ≤ log (D.b : ℝ) := ((le_max_left _ _).trans
        ((le_max_right _ _).trans (P.max_le_constantBound vacuumBound))).trans
          (P.constantBound_le_log vacuumBound D.constant_le)
      have hlogx : log (D.b : ℝ) ≤ x :=
        (le_self_pow₀ (by linarith) (by decide : (100 : ℕ) ≠ 0)).trans D.log_b_pow_le
      exact (Nat.cast_le.mp (hdlog.trans hlogx)).trans hx₁
    exact (Nat.mul_le_mul_left _ hd).trans (Nat.le_of_dvd D.b_pos D.order_mul_dvd_b)
  have hdisc := P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField
  have hm : 2 ≤ (2 : ℕ) ^ D.e := by
    simpa only [pow_one] using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) D.e_pos
  have cast_mem (p : ℕ) (hp : p ∈ Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hN := (logLevelMin_twoCutoff_weights_mem_Icc Finset.univ D.bPlaces hm hx₁ hbπ
    ⟨hdisc.1, hdisc.2.trans (by exact_mod_cast hq)⟩
    (cast_mem _ D.p₀_mem) (cast_mem _ D.p₁_mem)).1.trans D.log_N_mem.1
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hN

/-- The number of infinite places times `b⁸` is strictly smaller than the selected level.
This is the integral budget for the simultaneous cyclic ramification conditions. -/
theorem card_hostPlaces_mul_pow_eight_lt_level (D : AdmissibleData P vacuumBound x) :
    Fintype.card (InfinitePlace (P.hostField (22 * D.e))) * D.b ^ 8 < D.N := by
  have hlog := sixty_four_le_log_b D
  have hlog₀ : 0 < log (D.b : ℝ) := by linarith
  have hx : (100 : ℝ) ≤ x := by
    calc
      _ ≤ log (D.b : ℝ) ^ 2 := by nlinarith
      _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ x := D.log_b_pow_le
  have hm : (9 : ℝ) < (2 : ℝ) ^ D.e :=
    (lt_sqrt (by norm_num)).mpr (by linarith) |>.trans_le D.length_mem.1
  have hlevel : D.b ^ 9 < D.N := by
    have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
    have h := (mul_lt_mul_of_pos_right hm hlog₀).trans_le (chainLength_mul_log_b_le_log_level D)
    have h' : log ((D.b : ℝ) ^ (9 : ℕ)) < log (D.N : ℝ) := by
      simpa only [log_pow, Nat.cast_ofNat] using h
    exact_mod_cast (log_lt_log_iff (pow_pos hb _) (Nat.cast_pos.mpr D.prime_N.pos)).mp h'
  have hf : Fintype.card (InfinitePlace (P.hostField (22 * D.e))) ≤ D.b := by
    rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)), ZMod.card_units_eq_totient]
    exact (Nat.totient_le _).trans (Nat.le_of_dvd D.b_pos
      ((dvd_mul_right _ _).trans D.order_mul_dvd_b))
  refine lt_of_le_of_lt ?_ hlevel
  rw [pow_succ' D.b 8]
  exact Nat.mul_le_mul_right _ hf

/-- The total relative dimension cost for imposing one cyclic ramification condition
per infinite place is at most `b⁻⁸`. -/
theorem card_hostPlaces_div_level_sub_one_le (D : AdmissibleData P vacuumBound x) :
    (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ) / ((D.N : ℝ) - 1) ≤
      ((D.b : ℝ) ^ 8)⁻¹ := by
  have h := D.card_hostPlaces_mul_pow_eight_lt_level
  have hN : 1 < D.N := D.prime_N.one_lt
  have hden : 0 < (D.N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  rw [inv_eq_one_div, div_le_div_iff₀ hden (pow_pos hb _), one_mul, ← Nat.cast_one (R := ℝ),
    ← Nat.cast_sub hN.le]
  exact_mod_cast Nat.le_sub_one_of_lt h

end TauCeti.OneSidedBound.AdmissibleData
