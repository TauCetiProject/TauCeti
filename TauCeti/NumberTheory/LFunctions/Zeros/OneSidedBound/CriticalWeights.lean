/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds

/-!
# Critical weights for ratios of theta-lift characters

The quotient of two lift characters cancels the base cutoff weight and leaves a positive
multiple of the gap as the negative of its weight. The product at a grid turn instead adds
two cutoff weights. In both cases the weight is `-c`, where `c` lies between `5r` and `4b`
uniformly in the infinite place. These are the archimedean conditions
for forming the ramified Hecke-value ratios in the determinant and period comparisons.

The weights follow `New.Data.isRamifiedRatio_quotientRatio` and
`New.Data.isRamifiedRatio_turnRatio` in `New/Determinant/Chain/Moduli.lean` and
`New/Determinant/AuxiliaryForms/Turns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound.AdmissibleData

open Real Set

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}
variable (D : AdmissibleData P vacuumBound x)

/-- The nonnegative weight order `κⱼ` at a cyclotomic place label. The untwisted lift
character at index `j` has weight `-κⱼ` at this place. -/
def liftWeight (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) + (2 * j + 1) * (3 ^ D.e') ^ 8

/-- The lift weight is the cutoff weight plus the prescribed odd multiple of the half-gap. -/
theorem liftWeight_def (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.liftWeight j τ =
      (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) + (2 * j + 1) * (3 ^ D.e') ^ 8 :=
  (rfl)

/-- The weight difference cancels the cutoff term, so it is independent of the place. -/
@[simp] theorem liftWeight_sub (i j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (D.liftWeight j τ : ℤ) - D.liftWeight i τ =
      ((j : ℤ) - i) * (2 * (3 ^ D.e') ^ 8) := by
  simp only [liftWeight_def, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- The half-gap already dominates the largest critical argument. -/
private theorem criticalArgument_le_halfGap : 5 * (3 : ℕ) ^ D.e' ≤ (3 ^ D.e') ^ 8 := by
  have hr : 2 ≤ (3 : ℕ) ^ D.e' := by
    calc
      2 ≤ 3 ^ (1 : ℕ) := by decide
      _ ≤ 3 ^ D.e' := Nat.pow_le_pow_right (by decide) D.e'_pos
  exact (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans
    (sourceRank_add_rowStep_add_one_le_halfGap (m := (2 : ℕ) ^ D.e) hr))

/-- On the admissible scales the gap overhead of a shift with index at most `4m` is at most
`b`, by separation of the two cutoffs. -/
private theorem shift_le_longCutoff {n : ℕ} (hn : n ≤ 4 * (2 : ℕ) ^ D.e) :
    (n + 1) * (3 ^ D.e') ^ 8 ≤ D.b := by
  have hx : 3 ^ 8 ≤ x := by
    have h : (3 : ℝ) ^ 8 ≤ (x : ℝ) := calc
      _ ≤ (64 : ℝ) ^ 3 := by norm_num
      _ ≤ log (D.b : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) D.sixty_four_le_log_b _
      _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith [D.sixty_four_le_log_b]) (by decide)
      _ ≤ x := D.log_b_pow_le
    exact_mod_cast h
  have hm' : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * (x : ℝ) := calc
    _ ≤ (2 * √(x : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) D.length_mem.2 _
    _ = _ := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]; norm_num
  have hm : ((2 : ℕ) ^ D.e) ^ 2 ≤ 4 * x := by exact_mod_cast hm'
  calc
    _ ≤ x ^ 42 := by simpa only [zero_add] using
      (shiftedWeight_mem_Icc (κ := 0) hx hm D.rank_mem.2 hn).2
    _ ≤ x ^ (10 ^ 6) := pow_le_pow_right₀ (by omega) (by decide)
    _ ≤ D.x₁ := D.pow_x_le_x₁
    _ ≤ D.x₁ ^ (10 ^ 6) := Nat.le_self_pow (by decide) _
    _ ≤ D.b := D.pow_x₁_le_b

/-- For an increasing pair of lift indices, the negative weight of the quotient character
is at least `5r` and at most `b`. In particular it satisfies the critical weight condition
at every argument between `1` and `5r`. -/
theorem liftWeight_sub_mem_Icc {i j : ℕ} (hij : i < j) (hj : j ≤ 2 ^ D.e)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (D.liftWeight j τ : ℤ) - D.liftWeight i τ ∈ Icc (5 * (3 : ℤ) ^ D.e') D.b := by
  have hlo : (5 : ℤ) * 3 ^ D.e' ≤ (3 ^ D.e') ^ 8 := by
    exact_mod_cast D.criticalArgument_le_halfGap
  have hhi : (2 * (j : ℤ) + 1) * (3 ^ D.e') ^ 8 ≤ D.b := by
    exact_mod_cast D.shift_le_longCutoff (n := 2 * j) (by omega)
  rw [liftWeight_sub, ← mul_assoc]
  exact ⟨hlo.trans (le_mul_of_one_le_left (by positivity) (by omega)),
    (mul_le_mul_of_nonneg_right (by omega) (by positivity)).trans hhi⟩

/-- At a grid turn `(i,j)`, the product of the characters at indices `i+1` and `j+1`
has negative weight `κᵢ₊₁ + κⱼ₊₁`. This dominates all critical arguments and is at most `4b`. -/
theorem liftWeight_add_succ_mem_Icc {i j : ℕ} (hi : i < 2 ^ D.e) (hj : j < 2 ^ D.e)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.liftWeight (i + 1) τ + D.liftWeight (j + 1) τ ∈ Icc (5 * (3 : ℕ) ^ D.e') (4 * D.b) := by
  have hκ : (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) ≤ D.b :=
    (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces)
      ((Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁) D.order_mul_dvd_b).2.2
  have hsi := D.shift_le_longCutoff (n := 2 * (i + 1)) (by omega)
  have hsj := D.shift_le_longCutoff (n := 2 * (j + 1)) (by omega)
  have hg := D.criticalArgument_le_halfGap.trans
    (Nat.le_mul_of_pos_left (((3 : ℕ) ^ D.e') ^ 8)
      (show 0 < 2 * (i + 1) + 1 by omega))
  simp only [liftWeight_def, mem_Icc]
  exact ⟨by omega, by omega⟩

end TauCeti.OneSidedBound.AdmissibleData
