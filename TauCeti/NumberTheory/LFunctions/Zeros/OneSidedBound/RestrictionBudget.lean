/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant

/-!
# The level factor in restriction of a theta-lift chain

At restriction to the final lower-rank space, a place contributes the exponent `a - m * g`
on the identity fiber and `-m * g` otherwise, where `g` is the half-gap. Thus the inverse
power of the level prime retains a saving of `a * #Φ_a` in its exponent. The correction
`f * m * g` in the exponent incurs only polynomial cost on the logarithmic scale.

The branching exponent and its use in the size estimate follow `New.Data.branchExponent_eq`
and `New.Data.weylNormSq_restrictedChain_le` in `New/UpperBound/Objects/Weights.lean` and
`New/UpperBound/Size/ArchimedeanSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1), respectively.
-/

open Finset NumberField Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}

private theorem chainLength_sq_le (D : AdmissibleData P vacuumBound x) :
    ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * x := by
  calc
    _ ≤ (2 * √(x : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) D.length_mem.2 _
    _ = _ := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]; norm_num

private theorem sixty_four_le_log_cutoff (D : AdmissibleData P vacuumBound x) :
    64 ≤ log (D.b : ℝ) :=
  (le_max_left _ _).trans
    ((P.max_le_constantBound vacuumBound).trans (P.constantBound_le_log vacuumBound D.constant_le))

private theorem conductor_le (D : AdmissibleData P vacuumBound x) :
    (P.d : ℝ) * P.q₁ (22 * D.e) ≤ (x : ℝ) ^ 12 := by
  have hC := P.max_le_constantBound vacuumBound
  have hCL := P.constantBound_le_log vacuumBound D.constant_le
  have h64 : (64 : ℝ) ≤ P.constantBound vacuumBound := (le_max_left _ _).trans hC
  have hL : (10 : ℝ) ^ 12 ≤ log (D.b : ℝ) := by
    linarith [D.constant_le, log_le_self (log_natCast_nonneg D.b)]
  have hmax : max (10 ^ 12) (max (P.q₀ : ℝ) P.d) ≤ log (D.b : ℝ) :=
    max_le hL (by simpa only [max_comm (P.q₀ : ℝ) (P.d : ℝ)] using
      (le_max_right _ _).trans (hC.trans hCL))
  apply P.d_mul_q₁_le_pow_twelve
  · exact (pow_le_pow_left₀ (by positivity) hmax 4).trans
      ((pow_le_pow_right₀ (by linarith : 1 ≤ log (D.b : ℝ)) (by decide : 4 ≤ 100)).trans
        D.log_b_pow_le)
  · calc
      (2 : ℝ) ^ (22 * D.e) = (((2 : ℝ) ^ D.e) ^ 2) ^ 11 := by
        rw [← pow_mul, ← pow_mul]
        congr 1; omega
      _ ≤ (4 * (x : ℝ)) ^ 11 := pow_le_pow_left₀ (by positivity) D.chainLength_sq_le _
      _ = 2 ^ 22 * (x : ℝ) ^ 11 := by rw [mul_pow]; norm_num

private theorem log_levelPrime_le (D : AdmissibleData P vacuumBound x) :
    log (D.N : ℝ) ≤ 25 * (2 : ℝ) ^ D.e * log (D.b : ℝ) := by
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hxb : (x : ℝ) ^ 12 ≤ D.b := by
    exact_mod_cast ((pow_le_pow_left₀ (Nat.zero_le _) hxx₁ 12).trans
      ((pow_le_pow_right₀ D.x₁_pos (by decide : 12 ≤ 10 ^ 6)).trans D.pow_x₁_le_b))
  have hd := P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField
  rw [mul_comm] at hd
  have hd' : rootDiscr (P.hostField (22 * D.e)) ∈ Set.Icc 1 (D.b : ℝ) :=
    ⟨hd.1, hd.2.trans (D.conductor_le.trans hxb)⟩
  have h64 := D.sixty_four_le_log_cutoff
  have hbπ : 2 * π ≤ (D.b : ℝ) := by
    linarith [pi_lt_four, log_le_self (Nat.cast_nonneg (α := ℝ) D.b)]
  have hm : 2 ≤ (2 : ℕ) ^ D.e := by
    simpa only [pow_one] using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) D.e_pos
  have hcast {p : ℕ} (hp : p ∈ Set.Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Set.Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hU := logLevelMin_twoCutoff_weights_mem_Icc univ D.bPlaces hm hxx₁ hbπ hd'
    (hcast D.p₀_mem) (hcast D.p₁_mem)
  have hN := D.log_N_mem.2.trans (add_le_add_left hU.2 (√(log (D.b : ℝ))))
  push_cast at hN
  have hsqrt := sqrt_le_self_iff.mpr (Or.inr (by linarith : 1 ≤ log (D.b : ℝ)))
  have hm' : 1 ≤ (2 : ℝ) ^ D.e := one_le_pow₀ (by norm_num)
  linarith [le_mul_of_one_le_left (log_natCast_nonneg D.b) hm']

/-- The loss `f * m * g * log N` from the half-gap shift in the branching exponents is
polynomial in the short cutoff, where `f` is the number of cyclotomic place labels,
`m` is the number of lifts, and `g` is the eighth power of the target rank. -/
public theorem branching_level_correction_le (D : AdmissibleData P vacuumBound x) :
    (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
      (2 : ℝ) ^ D.e * ((3 : ℝ) ^ D.e') ^ 8 * log (D.N : ℝ) ≤ (x : ℝ) ^ 56 := by
  have h64 := D.sixty_four_le_log_cutoff
  have hL : log (D.b : ℝ) ≤ x := by
    have hL₁ : 1 ≤ log (D.b : ℝ) := by linarith
    exact (le_self_pow₀ hL₁ (by decide : 100 ≠ 0)).trans D.log_b_pow_le
  have hx : (3 : ℝ) ^ 8 ≤ x :=
    (by norm_num : (3 : ℝ) ^ 8 ≤ 64 ^ 3).trans
      ((pow_le_pow_left₀ (by norm_num) h64 3).trans
        ((pow_le_pow_right₀ (by linarith : 1 ≤ log (D.b : ℝ)) (by decide : 3 ≤ 100)).trans
          D.log_b_pow_le))
  have hq := (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (P.q₁ (22 * D.e)))
    (by exact_mod_cast P.prime_d.one_lt.le : (1 : ℝ) ≤ P.d)).trans D.conductor_le
  have hf : (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) ≤ (x : ℝ) ^ 12 := by
    rw [ZMod.card_units_eq_totient]
    exact (Nat.cast_le.mpr (Nat.totient_le _)).trans hq
  have hr : (3 : ℝ) ^ D.e' ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hg : ((3 : ℝ) ^ D.e') ^ 8 ≤ (x : ℝ) ^ 41 := by
    calc
      _ ≤ (3 * (x : ℝ) ^ 5) ^ 8 := by gcongr
      _ = 3 ^ 8 * (x : ℝ) ^ 40 := by rw [mul_pow, ← pow_mul]
      _ ≤ (x : ℝ) * (x : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (x : ℝ) ^ 41 := (pow_succ' _ _).symm
  calc
    _ ≤ (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        (2 : ℝ) ^ D.e * ((3 : ℝ) ^ D.e') ^ 8 * (25 * (2 : ℝ) ^ D.e * log (D.b : ℝ)) := by
      gcongr; exact D.log_levelPrime_le
    _ = 25 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        ((2 : ℝ) ^ D.e) ^ 2 * ((3 : ℝ) ^ D.e') ^ 8 * log (D.b : ℝ) := by ring
    _ ≤ 25 * (x : ℝ) ^ 12 * (4 * x) * (x : ℝ) ^ 41 * (x : ℝ) := by
      gcongr; exact D.chainLength_sq_le
    _ = 100 * (x : ℝ) ^ 55 := by ring
    _ ≤ (x : ℝ) * (x : ℝ) ^ 55 :=
      mul_le_mul_of_nonneg_right ((by norm_num : (100 : ℝ) ≤ 3 ^ 8).trans hx) (by positivity)
    _ = (x : ℝ) ^ 56 := (pow_succ' _ _).symm

/-- The inverse level power from all branching exponents retains the long-row saving.
The fixed negative shift at each place costs at most `exp (x ^ 56)` in this factor. -/
public theorem levelPrime_zpow_neg_sum_branchExponents_le (D : AdmissibleData P vacuumBound x) :
    let A := (univ : Finset (ZMod (P.q₁ (22 * D.e)))ˣ).filter
      fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1
    (D.N : ℝ) ^ (-(∑ τ : (ZMod (P.q₁ (22 * D.e)))ˣ,
      ((if τ ∈ A then (x * D.b : ℤ) else 0) - (2 : ℤ) ^ D.e * ((3 : ℤ) ^ D.e') ^ 8))) ≤
      exp ((x : ℝ) ^ 56 - A.card * ((x : ℝ) * D.b) * log (D.N : ℝ)) := by
  intro A
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.prime_N.pos
  rw [← rpow_intCast, rpow_def_of_pos hN, exp_le_exp]
  rw [sum_sub_distrib, sum_ite, filter_mem_eq_inter, univ_inter]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_zero, add_zero, Int.cast_neg,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  nlinarith only [D.branching_level_correction_le]

end TauCeti.OneSidedBound.AdmissibleData
