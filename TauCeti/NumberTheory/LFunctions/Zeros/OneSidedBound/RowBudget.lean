/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds

/-!
# Row budgets for admissible theta-lift chains

On the two-cutoff data, the square of the half-gap absorbs the extra columns from the
higher blocks of a lift diagram, and the sum of this allowance over the rows costs at
most `b`. The first row also pays for the cutoff weights. Bounding the resulting orders
by `2 * x * b` controls the logarithmic jet cost of the additional boxes.

The row and allowance are those of `New.Data.diagramWeight_le_rowMainLength_add_rowSlack`
and `New.Data.rowMainLength_add_rowSlack_le` in `New/UpperBound/Size` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
-/

public section

open Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}

private theorem three_pow_eight_le_cutoff (D : AdmissibleData P vacuumBound x) : 3 ^ 8 ≤ x := by
  have hL : 64 ≤ log (D.b : ℝ) := (le_max_left _ _).trans
    ((P.max_le_constantBound vacuumBound).trans (P.constantBound_le_log vacuumBound D.constant_le))
  have h : (3 : ℝ) ^ 8 ≤ x := calc
    _ ≤ (64 : ℝ) ^ 3 := by norm_num
    _ ≤ log (D.b : ℝ) ^ 3 := by gcongr
    _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ x := D.log_b_pow_le
  exact_mod_cast h

/-- At admissible scales the dyadic chain length is bounded by the short cutoff. -/
theorem chainLength_le_cutoff (D : AdmissibleData P vacuumBound x) : (2 : ℕ) ^ D.e ≤ x := by
  have hx := D.three_pow_eight_le_cutoff
  have hx₄ : 4 ≤ x := by omega
  have h₄ : (4 : ℝ) ≤ x := by exact_mod_cast hx₄
  have h : (2 : ℝ) ^ D.e ≤ x := D.length_mem.2.trans (by
    apply le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg x)
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]
    nlinarith only [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg x)])
  exact_mod_cast h

/-- The dyadic chain length is at most the target rank. -/
theorem chainLength_le_rank (D : AdmissibleData P vacuumBound x) : (2 : ℕ) ^ D.e ≤ 3 ^ D.e' :=
  D.chainLength_le_cutoff.trans ((Nat.le_self_pow (by decide) x).trans D.rank_mem.1)

/-- The uniform row allowance, the square of the half-gap, costs at most `b` in total
at any stage up to and including the last stage of the definite chain. -/
theorem definiteRank_mul_halfGap_sq_le (D : AdmissibleData P vacuumBound x) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) :
    let r := (3 : ℕ) ^ D.e'
    let k := r + 1 - 2 ^ D.e
    (k + j * (5 * r + 1)) * (r ^ 8) ^ 2 ≤ D.b := by
  intro r k
  have hx := D.three_pow_eight_le_cutoff
  have hjx := hj.trans D.chainLength_le_cutoff
  have hr : r ≤ 3 * x ^ 5 := D.rank_mem.2
  have hr₁ : 1 ≤ r := one_le_pow₀ (by decide : 1 ≤ (3 : ℕ))
  have hk : k ≤ r := by
    have hm₁ : 1 ≤ (2 : ℕ) ^ D.e := one_le_pow₀ (by decide)
    dsimp only [k]
    omega
  have hn : k + j * (5 * r + 1) ≤ x ^ 7 := calc
    _ ≤ r + x * (6 * r) := Nat.add_le_add hk (Nat.mul_le_mul hjx (by omega))
    _ ≤ x * r + x * (6 * r) := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ D.x_pos) _
    _ = (7 * x) * r := by ring
    _ ≤ (7 * x) * (3 * x ^ 5) := Nat.mul_le_mul_left _ hr
    _ = 21 * x ^ 6 := by ring
    _ ≤ x ^ 7 := by
      rw [pow_succ' x 6]; exact Nat.mul_le_mul_right _ (by omega)
  have hg : r ^ 8 ≤ x ^ 41 := calc
    _ ≤ (3 * x ^ 5) ^ 8 := Nat.pow_le_pow_left hr 8
    _ = 3 ^ 8 * x ^ 40 := by rw [mul_pow, ← pow_mul]
    _ ≤ x ^ 41 := by rw [pow_succ' x 40]; exact Nat.mul_le_mul_right _ hx
  calc
    _ ≤ x ^ 7 * (x ^ 41) ^ 2 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hg 2)
    _ = x ^ 89 := by rw [← pow_mul, ← pow_add]
    _ ≤ x ^ (10 ^ 6) := pow_le_pow_right₀ (by omega) (by decide)
    _ ≤ D.x₁ := D.pow_x_le_x₁
    _ ≤ D.x₁ ^ (10 ^ 6) := Nat.le_self_pow (by decide) _
    _ ≤ D.b := D.pow_x₁_le_b

/-- On admissible data the base row length plus its allowance bounds the actual length
and is at most twice the long order `x * b`. The first row has base length `x * b` at
class-one labels and zero elsewhere; subsequent rows below the initial rank have the
cutoff weight as base length. -/
theorem rowLen_liftDiagram_le_row_budget (D : AdmissibleData P vacuumBound x)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) {j : ℕ} (hj : j ≤ 2 ^ D.e) (i : ℕ) :
    let r := (3 : ℕ) ^ D.e'
    let k := r + 1 - 2 ^ D.e
    let g := r ^ 8
    let aτ := if ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 then x * D.b else 0
    let κ := if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁
    let μ := if i = 0 then aτ else if i < k then κ else 0
    let σ := (if i = 0 then D.b + x * D.b / D.x₁ else 0) + g ^ 2
    (ThetaLift.liftDiagram k (5 * r + 1) j aτ κ g).rowLen i ≤ μ + σ ∧ μ + σ ≤ 2 * (x * D.b) := by
  intro r k g aτ κ μ σ
  have hx := D.three_pow_eight_le_cutoff
  have hjx := hj.trans D.chainLength_le_cutoff
  have hx₃ : 3 ≤ x := by omega
  have hgap : (2 * j + 3) * g ≤ g ^ 2 := by
    rw [sq]
    apply Nat.mul_le_mul_right g
    calc
      2 * j + 3 ≤ 3 * x := by omega
      _ ≤ x ^ 2 := by simpa only [sq] using Nat.mul_le_mul_right x hx₃
      _ ≤ x ^ 5 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ r := D.rank_mem.1
      _ ≤ g := Nat.le_self_pow (by decide) r
  let n := k + j * (5 * r + 1)
  have hm : 2 ^ D.e ≤ r := D.chainLength_le_rank
  have hk : 0 < k := by dsimp only [k]; omega
  have hn : 0 < n := hk.trans_le (Nat.le_add_right _ _)
  have hgb : g ^ 2 ≤ D.b := (Nat.le_mul_of_pos_left _ hn).trans
    (D.definiteRank_mul_halfGap_sq_le hj)
  have hxx₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hκ : κ ≤ D.b := (dvd_and_cutoffWeight_mem_Icc _ hxx₁ D.order_mul_dvd_b).2.2
  have haτ : aτ ≤ x * D.b := by dsimp only [aτ]; split_ifs <;> omega
  by_cases hi : i < n
  · exact ThetaLift.rowLen_liftDiagram_le_row_budget hgap hgb hx₃ hxx₁ haτ hκ
      (⟨i, hi⟩ : Fin n)
  · have hni := Nat.le_of_not_gt hi
    have hik : ¬i < k := not_lt_of_ge ((Nat.le_add_right k (j * (5 * r + 1))).trans hni)
    rw [ThetaLift.rowLen_liftDiagram_eq_zero hni]
    dsimp only [μ, σ]
    simp only [(hn.trans_le hni).ne', hik, ite_false, zero_add, Nat.zero_le, true_and]
    have hb := Nat.le_mul_of_pos_left D.b D.x_pos
    omega

end TauCeti.OneSidedBound.AdmissibleData
