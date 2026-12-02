/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# Congruence errors for theta-lift jets

The valuation bound for a jet loses a logarithmic term in the number of boxes of the
lift diagram. The rank and the diagram size enter this term, but the two separated
cutoffs allow it to be paid from the reciprocal-prime budget of one lift. For the
one-lift divisibility bound, count the boxes in columns of height below the next rank
**before** erasing any marked columns. The inequality also holds for smaller box counts
satisfying the same cap, including zero.

This is the logarithmic error in `New.Data.le_divisibilityBound`, in
`grh/src/New/UpperBound/Divisibility/JetExponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

open Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

/-- The term `f n³ (1 + log_p (max B 1))` costs at most half the one-lift loss budget.
Here `n` is bounded by the last rank, and the box cap allows at most `n` rows of length
`2xb` at each of the `f` places. For the one-lift divisibility bound at step `j`, take
`n = n_{j+1}` and let `B` count boxes in columns of height below `n` before erasure.
The estimate is uniform over real bases `2 ≤ p ≤ x₁`, in particular over all small primes. -/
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
  have hL : 64 ≤ L := D.sixty_four_le_log_b
  have hLx : L ≤ x :=
    (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 100 ≠ 0)).trans D.log_b_pow_le
  have hxR : (20 : ℝ) ≤ x := by linarith
  have hx : 20 ≤ x := by exact_mod_cast hxR
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hx₁b : D.x₁ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  have hm : m ≤ x := D.chainLength_le_cutoff
  have hn' : n ≤ x ^ 7 := hn.trans (definiteRank_le_pow_seven hx hm D.rank_mem.2)
  have hn₀ : n ≤ D.b := hn'.trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 10 ^ 6)).trans
      (D.pow_x_le_x₁.trans hx₁b))
  have hf_totient : f = (P.q₁ (22 * D.e)).totient := by
    simpa only [f] using ZMod.card_units_eq_totient (P.q₁ (22 * D.e))
  have hf : f ≤ D.b := by
    rw [hf_totient]
    exact (Nat.totient_le _).trans (Nat.le_of_dvd D.b_pos
      ((dvd_mul_right _ D.x₁).trans D.order_mul_dvd_b))
  have hb : 2 ≤ D.b := by omega
  have hxb : x ≤ D.b := hxx₁.trans hx₁b
  have hbox : max B 1 ≤ D.b ^ 5 := by
    refine max_le (hB.trans ?_) (Nat.one_le_pow _ _ (by omega))
    calc
      2 * (x * D.b) * f * n ≤ D.b * (D.b * D.b) * D.b * D.b := by gcongr
      _ = D.b ^ 5 := by ring
  have hboxR : max (B : ℝ) 1 ≤ (D.b : ℝ) ^ 5 := by exact_mod_cast hbox
  have hlog := one_add_logb_le_log_sq_div_two_of_le_pow (k := 5) hp (by norm_num; linarith [hL])
    (by positivity) hboxR
  have hsep : D.x₁ ^ 24 ≤ D.b :=
    (Nat.pow_le_pow_right D.x₁_pos (by decide : 24 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
  have hprod := mul_rank_pow_three_mul_second_cutoff_le_large_cutoff (by omega)
    (hm.trans (by omega)) hn' hxx₁ hsep
  have hprodR : (m : ℝ) * (n : ℝ) ^ 3 * p ≤ D.b :=
    (mul_le_mul_of_nonneg_left hpx (by positivity)).trans (by exact_mod_cast hprod)
  have hm₀ : 0 < (m : ℝ) := by dsimp only [m]; positivity
  have hp₀ : 0 < p := by linarith
  refine (le_div_iff₀ (mul_pos (mul_pos (by norm_num : 0 < (2 : ℝ)) hm₀) hp₀)).2 ?_
  calc
    _ ≤ (f : ℝ) * (n : ℝ) ^ 3 * (L ^ 2 / 2) * (2 * (m : ℝ) * p) := by gcongr
    _ = (f : ℝ) * L ^ 2 * ((m : ℝ) * (n : ℝ) ^ 3 * p) := by ring
    _ ≤ (f : ℝ) * L ^ 2 * ((x : ℝ) * D.b) :=
      mul_le_mul_of_nonneg_left (hprodR.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
        (by positivity)
    _ = _ := by ring

end TauCeti.OneSidedBound.AdmissibleData
