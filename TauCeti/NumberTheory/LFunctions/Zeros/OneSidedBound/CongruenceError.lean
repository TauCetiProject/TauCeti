/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds

/-!
# Congruence errors for theta-lift jets

The valuation bound for a jet loses a logarithmic term in the number of boxes of the
lift diagram. The rank and the diagram size enter this term, but the two separated
cutoffs allow it to be paid from the reciprocal-prime budget of one lift. The estimate
uses only a box-count upper bound, so it applies unchanged after erasing columns.

This is the logarithmic error in `New.Data.le_divisibilityBound`, in
`grh/src/New/UpperBound/Divisibility/JetExponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

open Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

-- Absorb the fixed factor in the final-rank estimate using the lower cutoff bound.
private theorem rank_le_pow_seven {P : Parameters} {vacuumBound : ℝ≥0} {x n : ℕ}
    (D : AdmissibleData P vacuumBound x)
    (hn : n ≤ 3 ^ D.e' + 1 - 2 ^ D.e + 2 ^ D.e * (5 * 3 ^ D.e' + 1)) : n ≤ x ^ 7 := by
  have hx₀ : 0 < (x : ℝ) := Nat.cast_pos.mpr D.x_pos
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
  have hC : (64 : ℝ) ≤ P.constantBound vacuumBound :=
    (le_max_left _ _).trans (P.max_le_constantBound vacuumBound)
  have hloglog : 64 ≤ log (log (D.b : ℝ)) := by linarith only [hC, D.constant_le]
  have hL : 0 < log (D.b : ℝ) := lt_of_le_of_ne (log_natCast_nonneg D.b) fun he ↦ by
    rw [← he, log_zero] at hloglog
    norm_num at hloglog
  have h := log_le_log (pow_pos hL 100) D.log_b_pow_le
  rw [log_pow, Nat.cast_ofNat] at h
  have hexp := (le_log_iff_exp_le hx₀).mp (show 12 ≤ log (x : ℝ) by linarith)
  have hm₁ : √(x : ℝ) ≤ ↑((2 : ℕ) ^ D.e) := by simpa using D.length_mem.1
  have hm₂ : (↑((2 : ℕ) ^ D.e) : ℝ) ≤ 2 * √(x : ℝ) := by simpa using D.length_mem.2
  have hlast := (lastRank_mem_Icc D.x_pos hm₁ hm₂ D.rank_mem.1 D.rank_mem.2).2
  exact_mod_cast (calc
    (n : ℝ) ≤ _ := Nat.cast_le.mpr hn
    _ ≤ exp 12 * (x : ℝ) ^ (11 / 2 : ℝ) := hlast
    _ ≤ (x : ℝ) * (x : ℝ) ^ (6 : ℕ) := by
      rw [← rpow_natCast]
      exact mul_le_mul hexp (rpow_le_rpow_of_exponent_le hx (by norm_num))
        (rpow_nonneg hx₀.le _) hx₀.le
    _ = (x : ℝ) ^ (7 : ℕ) := (pow_succ' _ 6).symm)

-- Cutoff separation pays for the rank cubed and the number of lifts at once.
private theorem mul_rank_cube_mul_cutoff_le {x m n x₁ b : ℕ} (hx : 2 ≤ x)
    (hm : m ≤ 2 * x) (hn : n ≤ x ^ 7) (hxx₁ : x ≤ x₁) (hsep : x₁ ^ (10 ^ 6) ≤ b) :
    m * n ^ 3 * x₁ ≤ b := by
  have hsmall : m * n ^ 3 ≤ x ^ 23 := calc
    _ ≤ (2 * x) * (x ^ 7) ^ 3 := by gcongr
    _ = 2 * x ^ 22 := by ring
    _ ≤ x ^ 23 := by rw [pow_succ' x 22]; exact Nat.mul_le_mul_right _ hx
  have hpow : x ^ 23 ≤ x₁ ^ (10 ^ 6 - 1) :=
    (Nat.pow_le_pow_left hxx₁ _).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 23 ≤ 10 ^ 6 - 1))
  calc
    _ ≤ x ^ 23 * x₁ := Nat.mul_le_mul_right _ hsmall
    _ ≤ x₁ ^ (10 ^ 6) := by
      simpa only [← pow_succ, show 10 ^ 6 - 1 + 1 = 10 ^ 6 by decide] using
        Nat.mul_le_mul_right x₁ hpow
    _ ≤ b := hsep

-- Compare the logarithm at the smallest permitted base, including empty diagrams.
private theorem log_box_count_le {B b : ℕ} {p : ℝ} (hL : 64 ≤ log (b : ℝ))
    (hp : 2 ≤ p) (hbox : max B 1 ≤ b ^ 5) :
    1 + logb p (max (B : ℝ) 1) ≤ log (b : ℝ) ^ 2 / 2 := by
  have hlogB : log (max (B : ℝ) 1) ≤ 5 * log (b : ℝ) := by
    have hh : max (B : ℝ) 1 ≤ (b : ℝ) ^ (5 : ℕ) := by exact_mod_cast hbox
    have hpos : (0 : ℝ) < max (B : ℝ) 1 := zero_lt_one.trans_le (le_max_right ..)
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hpos hh
  have hlogp : (1 / 2 : ℝ) ≤ log p := by
    have h := (one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)).trans
      (log_le_log (by norm_num) hp)
    norm_num at h ⊢
    exact h
  have hp₀ : 0 < log p := by linarith
  have hh : logb p (max (B : ℝ) 1) ≤ 10 * log (b : ℝ) := by
    rw [← log_div_log, div_le_iff₀ hp₀]
    nlinarith only [hlogB, mul_nonneg (show 0 ≤ log (b : ℝ) by linarith) (sub_nonneg.mpr hlogp)]
  nlinarith only [hh, hL, sq_nonneg (log (b : ℝ) - 64)]

/-- The term `f n³ (1 + log_p (max B 1))` costs at most half the one-lift loss budget.
Here `n` is bounded by the last rank, and `B` counts boxes in diagrams with at most `n`
rows of length `2xb` at each of the `f` places. The estimate is uniform over real bases
`2 ≤ p ≤ x₁`, in particular over all small primes. -/
theorem jet_congruence_error_le {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {n B : ℕ} {p : ℝ}
    (hp : 2 ≤ p) (hpx : p ≤ D.x₁)
    (hn : n ≤ 3 ^ D.e' + 1 - 2 ^ D.e + 2 ^ D.e * (5 * 3 ^ D.e' + 1))
    (hB : B ≤ 2 * (x * D.b) * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * n) :
    let f : ℝ := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
    let m : ℝ := ↑((2 : ℕ) ^ D.e)
    f * (n : ℝ) ^ 3 * (1 + logb p (max (B : ℝ) 1)) ≤
      f * ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 2 / (2 * m * p) := by
  dsimp only
  let f := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
  let m : ℕ := 2 ^ D.e
  let L := log (D.b : ℝ)
  have hL : 64 ≤ L :=
    ((le_max_left _ _).trans (P.max_le_constantBound vacuumBound)).trans
      (P.constantBound_le_log vacuumBound D.constant_le)
  have hx : 2 ≤ x := by
    have hle := (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 100 ≠ 0)).trans D.log_b_pow_le
    exact_mod_cast (show (2 : ℝ) ≤ x by linarith)
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hx₁b : D.x₁ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hmR : (m : ℝ) ≤ 2 * x := by
    have hsqrt := sqrt_le_self_iff.mpr (.inr hxR)
    simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using
      D.length_mem.2.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
  have hm : m ≤ 2 * x := by exact_mod_cast hmR
  have hn' : n ≤ x ^ 7 := rank_le_pow_seven D hn
  have hn₀ : n ≤ D.b := hn'.trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 10 ^ 6)).trans
      (D.pow_x_le_x₁.trans hx₁b))
  have hf : f ≤ D.b := by
    rw [show f = (P.q₁ (22 * D.e)).totient from ZMod.card_units_eq_totient _]
    exact (Nat.totient_le _).trans <| (Nat.le_mul_of_pos_right _ D.x₁_pos).trans
      (Nat.le_of_dvd D.b_pos D.order_mul_dvd_b)
  have hb : 2 ≤ D.b := by omega
  have hxb : x ≤ D.b := hxx₁.trans hx₁b
  have hbox : max B 1 ≤ D.b ^ 5 := by
    refine max_le ((show B ≤ 2 * (x * D.b) * f * n from hB).trans ?_)
      (Nat.one_le_pow _ _ (by omega))
    calc
      _ ≤ D.b * (D.b * D.b) * D.b * D.b := by gcongr
      _ = D.b ^ 5 := by ring
  have hlog := log_box_count_le hL hp hbox
  have hprod := mul_rank_cube_mul_cutoff_le hx hm hn' hxx₁ D.pow_x₁_le_b
  have hprodR : (m : ℝ) * (n : ℝ) ^ 3 * p ≤ D.b :=
    (mul_le_mul_of_nonneg_left hpx (by positivity)).trans (by exact_mod_cast hprod)
  have hm₀ : 0 < (m : ℝ) := by dsimp only [m]; positivity
  have hp₀ : 0 < p := by linarith
  refine (le_div_iff₀ (mul_pos (mul_pos (by norm_num : 0 < (2 : ℝ)) hm₀) hp₀)).2 ?_
  calc
    _ ≤ (f : ℝ) * (n : ℝ) ^ 3 * (L ^ 2 / 2) * (2 * (m : ℝ) * p) := by gcongr
    _ = (f : ℝ) * L ^ 2 * ((m : ℝ) * (n : ℝ) ^ 3 * p) := by ring
    _ ≤ (f : ℝ) * L ^ 2 * ((x : ℝ) * D.b) :=
      mul_le_mul_of_nonneg_left (hprodR.trans (le_mul_of_one_le_left (by positivity) hxR))
        (by positivity)
    _ = _ := by ring

end TauCeti.OneSidedBound.AdmissibleData
