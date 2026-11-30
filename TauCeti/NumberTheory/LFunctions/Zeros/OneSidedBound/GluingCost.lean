/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# The archimedean cost of residue choices in a theta-lift chain

Each double lift introduces residue-vector choices at the places of the level factor.
Their multiplicity grows exponentially in the middle ranks, but its logarithm is
polynomial in the short cutoff. This controls the cost of summing the unweighted
residue-vector expansion of a glued lift.

The coefficient budget is that in `New.Data.weylNormSq_restrictedChain_le` in
[`New/UpperBound/Size/ArchimedeanSize.lean`][short-proof] of lsernau/grh-lean.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open Real NumberField Set
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

private theorem log_b_ge_fixed_scales : max (10 ^ 12) (max (P.q₀ : ℝ) P.d) ≤ log D.b := by
  have hC := P.max_le_constantBound C
  have h64 : (64 : ℝ) ≤ P.constantBound C := (le_max_left _ _).trans hC
  have hL := h64.trans (P.constantBound_le_log C D.constant_le)
  have h := D.constant_le.trans (log_le_self (by linarith : 0 ≤ log (D.b : ℝ)))
  have haux : P.constantBound C ≤ 10 ^ 12 * P.constantBound C := by linarith
  refine max_le (by linarith) ?_
  simpa only [max_comm (P.d : ℝ) (P.q₀ : ℝ)] using
    (le_max_right _ _).trans (hC.trans (haux.trans h))

private theorem conductor_le_cutoff_pow : (P.d : ℝ) * P.q₁ (22 * D.e) ≤ (x : ℝ) ^ 12 := by
  have hL := D.log_b_ge_fixed_scales
  have hL₁ : 1 ≤ log (D.b : ℝ) := by
    linarith [(le_max_left _ _).trans hL]
  apply P.d_mul_q₁_le_pow_twelve
  · exact ((pow_le_pow_left₀ (by positivity) hL 4).trans
      (pow_le_pow_right₀ hL₁ (by decide))).trans D.log_b_pow_le
  · have hsq : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * x := by
      calc
        _ ≤ (2 * √(x : ℝ)) ^ 2 := by gcongr; exact D.length_mem.2
        _ = _ := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]; norm_num
    calc
      (2 : ℝ) ^ (22 * D.e) = (((2 : ℝ) ^ D.e) ^ 2) ^ 11 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        omega
      _ ≤ (4 * (x : ℝ)) ^ 11 := by gcongr
      _ = _ := by rw [mul_pow]; norm_num

private theorem large_cutoff (D : AdmissibleData P C x) : (10 ^ 12 : ℝ) ≤ x := by
  have hL : (10 ^ 12 : ℝ) ≤ log (D.b : ℝ) := (le_max_left _ _).trans D.log_b_ge_fixed_scales
  have hL₁ : 1 ≤ log (D.b : ℝ) := by linarith
  exact hL.trans ((le_self_pow₀ hL₁ (by decide)).trans D.log_b_pow_le)

private theorem log_levelPrime_le_cutoff_cubed : log (D.N : ℝ) ≤ (x : ℝ) ^ 3 := by
  have hL : 1 ≤ log (D.b : ℝ) := by
    linarith [(le_max_left _ _).trans D.log_b_ge_fixed_scales]
  have hLx : log (D.b : ℝ) ≤ x := (le_self_pow₀ hL (by decide)).trans D.log_b_pow_le
  have hbx : (x : ℝ) ^ 12 ≤ D.b := by
    exact_mod_cast (show x ^ 12 ≤ D.b from
      ((pow_le_pow_right₀ D.x_pos (by decide)).trans D.pow_x_le_x₁).trans
        ((Nat.le_self_pow (by decide) _).trans D.pow_x₁_le_b))
  have hdisc := P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField
  have hdisc' : rootDiscr (P.hostField (22 * D.e)) ∈ Icc 1 (D.b : ℝ) :=
    ⟨hdisc.1, hdisc.2.trans ((mul_comm _ _).le.trans (D.conductor_le_cutoff_pow.trans hbx))⟩
  have hbπ : 2 * π ≤ (D.b : ℝ) := by
    linarith [pi_lt_four, log_le_self (Nat.cast_nonneg D.b),
      (le_max_left _ _).trans D.log_b_ge_fixed_scales]
  have hxx₁ := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans D.pow_x_le_x₁
  have hm : 2 ≤ (2 : ℕ) ^ D.e := by
    simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) D.e_pos
  have hp {p : ℕ} (h : p ∈ Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have h := logLevelMin_twoCutoff_weights_mem_Icc Finset.univ D.bPlaces hm hxx₁ hbπ hdisc'
    (hp D.p₀_mem) (hp D.p₁_mem)
  have hN := D.log_N_mem.2.trans (add_le_add_left h.2 (√(log (D.b : ℝ))))
  have hroot := sqrt_le_self_iff.2 (Or.inr hL)
  have hm₁ : (1 : ℝ) ≤ ((2 : ℕ) ^ D.e : ℕ) := by exact_mod_cast (show 1 ≤ 2 ^ D.e by omega)
  have hmx : (((2 : ℕ) ^ D.e : ℕ) : ℝ) ≤ x := by exact_mod_cast D.chainLength_le_cutoff
  calc
    _ ≤ 25 * (((2 : ℕ) ^ D.e : ℕ) : ℝ) * log (D.b : ℝ) := by
      linarith only [hN, hroot, le_mul_of_one_le_left (by positivity : 0 ≤ log (D.b : ℝ)) hm₁]
    _ ≤ 25 * (x : ℝ) * x := by gcongr
    _ ≤ _ := by
      rw [pow_succ', sq, ← mul_assoc]
      gcongr
      linarith [D.large_cutoff]

private theorem levelPlaceCount_le_cutoff_pow : (D.levelPrimePlaces.card : ℝ) ≤ (x : ℝ) ^ 12 := by
  rw [D.card_levelPrimePlaces, Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)),
    ZMod.card_units_eq_totient]
  calc
    _ ≤ (P.q₁ (22 * D.e) : ℝ) := by exact_mod_cast Nat.totient_le _
    _ ≤ _ := (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast P.prime_d.pos)).trans
      D.conductor_le_cutoff_pow

/-- The logarithm of the residue-vector multiplicity for gluing the double lifts, using
one vector of the final definite rank per place and per double lift, is at most `x⁶⁰`.
Using the final rank gives an upper bound for the count with the individual middle ranks. -/
theorem log_gluingMultiplicity_le :
    let m := (2 : ℕ) ^ D.e
    let r := (3 : ℕ) ^ D.e'
    let n := r + 1 - m + m * (5 * r + 1)
    log ((D.N : ℝ) ^ (D.levelPrimePlaces.card * (m / 2) * n)) ≤ (x : ℝ) ^ 60 := by
  intro m r n
  have hx : (1 : ℝ) ≤ x := by linarith [D.large_cutoff]
  have hn : (n : ℝ) ≤ (x : ℝ) ^ 7 := by
    have hfinal := (lastRank_mem_Icc (m := m) D.x_pos
      (by simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.1)
      (by simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.2)
      D.rank_mem.1 D.rank_mem.2).2
    refine hfinal.trans ?_
    have hexp : exp 12 ≤ (x : ℝ) := by
      calc
        _ = exp 1 ^ 12 := by rw [← exp_natCast_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 12 := by gcongr; exact exp_one_lt_three.le
        _ ≤ _ := (by norm_num : (3 : ℝ) ^ 12 ≤ 10 ^ 12).trans D.large_cutoff
    calc
      _ ≤ (x : ℝ) * (x : ℝ) ^ (6 : ℝ) :=
        mul_le_mul hexp (rpow_le_rpow_of_exponent_le hx (by norm_num))
          (by positivity) (by positivity)
      _ = _ := by rw [rpow_ofNat, pow_succ' (x : ℝ) 6]
  have hm : ((m / 2 : ℕ) : ℝ) ≤ x := by
    exact_mod_cast (Nat.div_le_self m 2).trans D.chainLength_le_cutoff
  rw [log_pow]
  push_cast
  calc
    _ ≤ (x : ℝ) ^ 12 * x * (x : ℝ) ^ 7 * (x : ℝ) ^ 3 := by
      gcongr
      · exact D.levelPlaceCount_le_cutoff_pow
      · exact D.log_levelPrime_le_cutoff_cubed
    _ = (x : ℝ) ^ 23 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by decide)

end TauCeti.OneSidedBound.AdmissibleData
