/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.ModularForms.ThetaLift.RamifiedCodimension
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# Ramification budget at the theta-lift level prime

The logarithmic level window forces the level prime `N` to be at least `b ^ m`, where `m` is
the chain length. The number `f` of infinite places of the cyclotomic host is at most `b`,
since the cyclotomic order divides `b`. The resulting bounds `f / (N - 1) ≤ b⁻⁸` and
`f * b ^ 8 < N` are numerical inputs to the codimension estimate for the ramified source.
The upper end of the same window bounds the logarithmic cost of `N` in divisibility normalization.

The estimates follow `New.Data.log_N_mem_Icc` and `New.Data.f_div_N_sub_one_le` in
`New/Reduction/Data/LevelAndTwists.lean` and `New/UpperBound/Size/ShortColumns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/New).
-/

public section

open NumberField Real Set
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The scale of admissible data has logarithm at least `64`. -/
theorem sixty_four_le_log_b : 64 ≤ log (D.b : ℝ) :=
  ((le_max_left _ _).trans (P.max_le_constantBound vacuumBound)).trans
    (P.constantBound_le_log vacuumBound D.constant_le)

/-- The level prime is at least `b ^ m`, where `m = 2 ^ e` is the chain length. -/
theorem pow_chainLength_le_level : D.b ^ (2 ^ D.e : ℕ) ≤ D.N := by
  have hb : 0 < (D.b : ℝ) := Nat.cast_pos.mpr D.b_pos
  have hL : log (2 * π) ≤ log (D.b : ℝ) :=
    (log_le_self (by positivity)).trans (by linarith [pi_lt_four, D.sixty_four_le_log_b])
  have hm : (2 : ℕ) ≤ 2 ^ D.e := le_self_pow₀ (by norm_num) D.e_pos.ne'
  have hL₀ := log_natCast_nonneg D.b
  have hM : (D.b : ℝ) ^ 20 ≤ (D.p₀ : ℝ) * D.p₁ := by
    have h₀ : (D.b : ℝ) ^ 10 ≤ D.p₀ := by exact_mod_cast D.p₀_mem.1
    have h₁ : (D.b : ℝ) ^ 10 ≤ D.p₁ := by exact_mod_cast D.p₁_mem.1
    simpa only [← pow_add] using mul_le_mul h₀ h₁ (by positivity) (by positivity)
  have hb₁ : 1 ≤ (D.b : ℝ) := by exact_mod_cast D.b_pos
  have h₂₀ : exp (20 * log (D.b : ℝ)) = (D.b : ℝ) ^ 20 := by
    simpa only [log_pow, Nat.cast_ofNat] using exp_log (pow_pos hb 20)
  -- Use the lower inputs to the level estimate, so no upper bound on the root discriminant
  -- or on the mean log weight is needed.
  have hmin := (ThetaLift.logLevelMin_mem_Icc hm hL (w := 0) (M := (D.b : ℝ) ^ 20)
    (D := 1) ⟨le_rfl, hL₀⟩
    ⟨h₂₀.le, h₂₀ ▸ exp_le_exp.mpr (by linarith)⟩
    ⟨le_rfl, (exp_log hb).symm ▸ hb₁⟩).1
  have hrd := TauCeti.NumberField.one_le_rootDiscr (P.hostField (22 * D.e))
  have hratio : (D.b : ℝ) ^ 20 * 1 / (2 * π) ≤
      (D.p₀ : ℝ) * D.p₁ * rootDiscr (P.hostField (22 * D.e)) / (2 * π) := by gcongr
  have hm' : 0 ≤ ((2 ^ D.e : ℕ) : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.one_le_of_lt hm))
  have hlog := calc
    ((2 ^ D.e : ℕ) : ℝ) * log (D.b : ℝ) ≤ _ := hmin
    _ ≤ _ := by
      rw [ThetaLift.logLevelMin_def, ThetaLift.logLevelMin_def]
      gcongr
      exact Finset.expect_nonneg fun v _ ↦ log_natCast_nonneg _
    _ ≤ log (D.N : ℝ) := D.log_N_mem.1
  have hpow := (log_le_log_iff (pow_pos hb (2 ^ D.e)) (Nat.cast_pos.mpr D.prime_N.pos)).mp
    ((log_pow _ _).trans_le hlog)
  exact_mod_cast hpow

/-- The level prime contributes at most `30 * m * log b` to logarithmic sums, where
`m` is the length of the chain. -/
theorem log_levelPrime_le : log (D.N : ℝ) ≤ 30 * (2 : ℝ) ^ D.e * log (D.b : ℝ) := by
  have hL := D.sixty_four_le_log_b
  have hLx : log (D.b : ℝ) ≤ x := calc
    _ ≤ log (D.b : ℝ) ^ 100 := le_self_pow₀ (by linarith) (by decide)
    _ ≤ _ := D.log_b_pow_le
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hd : (P.d : ℝ) ≤ D.x₁ := calc
    _ ≤ P.constantBound vacuumBound :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (P.max_le_constantBound vacuumBound))
    _ ≤ log (D.b : ℝ) := P.constantBound_le_log vacuumBound D.constant_le
    _ ≤ D.x₁ := hLx.trans (Nat.cast_le.mpr hxx₁)
  have hq : (P.q₁ (22 * D.e) : ℝ) * D.x₁ ≤ D.b := by
    exact_mod_cast Nat.le_of_dvd D.b_pos D.order_mul_dvd_b
  have hrd := P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField
  have hrd' : rootDiscr (P.hostField (22 * D.e)) ∈ Icc 1 (D.b : ℝ) :=
    ⟨hrd.1, hrd.2.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans hq)⟩
  have hπ : 2 * π ≤ (D.b : ℝ) := by linarith [pi_lt_four, log_le_self (Nat.cast_nonneg D.b)]
  have hm : (2 : ℕ) ≤ 2 ^ D.e := le_self_pow₀ (by decide) D.e_pos.ne'
  have haux {p : ℕ} (hp : p ∈ Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hmin := (logLevelMin_twoCutoff_weights_mem_Icc Finset.univ D.bPlaces hm hxx₁ hπ hrd'
    (haux D.p₀_mem) (haux D.p₁_mem)).2
  have hsqrt : √(log (D.b : ℝ)) ≤ log (D.b : ℝ) := sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hmR : (1 : ℝ) ≤ (2 : ℝ) ^ D.e := one_le_pow₀ (by norm_num)
  have hwindow := D.log_N_mem.2
  push_cast at hmin hwindow
  have hmL := le_mul_of_one_le_left (log_natCast_nonneg D.b) hmR
  linarith only [hwindow, hmin, hsqrt, hmL, log_natCast_nonneg D.b]

/-- The level prime lies beyond the power `b ^ 101` of the large cutoff. -/
theorem pow_101_le_level : D.b ^ 101 ≤ D.N := by
  have hx₀ : (10 : ℝ) ^ 8 ≤ x := calc
    _ ≤ log (D.b : ℝ) ^ (8 : ℕ) := by gcongr; linarith [D.sixty_four_le_log_b]
    _ ≤ log (D.b : ℝ) ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by linarith [D.sixty_four_le_log_b]) (by decide)
    _ ≤ x := D.log_b_pow_le
  have hsq := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
  rw [sq_sqrt (Nat.cast_nonneg x)] at hsq
  have hsq' : x ≤ (2 ^ D.e : ℕ) ^ 2 := by exact_mod_cast hsq
  have hm := ten_thousand_le_chainLength (by exact_mod_cast hx₀) hsq'
  exact (pow_le_pow_right₀ D.b_pos (by omega : 101 ≤ (2 : ℕ) ^ D.e)).trans
    D.pow_chainLength_le_level

/-- The number of infinite places of the cyclotomic host divided by `N - 1` is at most
`1 / b ^ 8`. -/
theorem f_div_level_sub_one_le :
    (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ) / ((D.N : ℝ) - 1) ≤
      1 / (D.b : ℝ) ^ 8 := by
  have hq := (dvd_mul_right (P.q₁ (22 * D.e)) D.x₁).trans D.order_mul_dvd_b
  have hf : Fintype.card (InfinitePlace (P.hostField (22 * D.e))) ≤ D.b := by
    rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)), ZMod.card_units_eq_totient]
    exact (Nat.totient_le _).trans (Nat.le_of_dvd D.b_pos hq)
  exact f_div_N_sub_one_le hf
    ((pow_le_pow_right₀ D.b_pos (by decide : 10 ≤ 101)).trans D.pow_101_le_level)

/-- The number of infinite places of the cyclotomic host times `b ^ 8` is strictly less
than the level prime `N`. This is the natural-number budget for selecting translates
under the cyclic ramification conditions. -/
theorem card_infinitePlace_mul_b_pow_eight_lt_level :
    Fintype.card (InfinitePlace (P.hostField (22 * D.e))) * D.b ^ 8 < D.N := by
  have hN : 1 < D.N := D.prime_N.one_lt
  have hden : 0 < (D.N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hb : 0 < (D.b : ℝ) := Nat.cast_pos.mpr D.b_pos
  have h := (div_le_div_iff₀ hden (pow_pos hb 8)).mp D.f_div_level_sub_one_le
  rw [one_mul, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hN.le] at h
  have hnat : Fintype.card (InfinitePlace (P.hostField (22 * D.e))) * D.b ^ 8 ≤ D.N - 1 := by
    exact_mod_cast h
  omega

end TauCeti.OneSidedBound.AdmissibleData
