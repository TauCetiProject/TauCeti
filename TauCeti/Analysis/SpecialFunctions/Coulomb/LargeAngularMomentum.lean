/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.SpecialFunctions.Coulomb.RegularSolution
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The regular Coulomb function for large `ℓ`

For real `ε` and `r`, the regular Coulomb function `f(ε, ℓ; r) = r^{ℓ+1} ∑_k α_k r^k`
(`TauCeti.coulombEnergyF`, DLMF 33.19.1) is asymptotic to its leading term as `ℓ → ∞`
(DLMF 33.18.1):

`f(ε, ℓ; r) ∼ (2r)^{ℓ+1}/(2ℓ + 1)!`.

The proof is a bound on the coefficients that is uniform in `ℓ`. With `c = 2 + |ε|`, the recurrence
`(k + 2)(k + 2ℓ + 3) α_{k+2} + 2 α_{k+1} + ε α_k = 0` gives `|α_k| ≤ α₀ c^k/k!` by induction, and
then `|α_{k+1}| ≤ α₀ c^{k+1}/(k! (ℓ + 1))`, so that the terms after the first sum to at most
`α₀ |r|^{ℓ+1} c|r| e^{c|r|}/(ℓ + 1)`.

## Main results

* `TauCeti.abs_coulombEnergyF_sub_le`: for all `ε`, `ℓ` and `r`,
  `|f(ε, ℓ; r) - (2r)^{ℓ+1}/(2ℓ + 1)!| ≤ (2|r|)^{ℓ+1}/(2ℓ + 1)! · c|r| e^{c|r|}/(ℓ + 1)` with
  `c = 2 + |ε|`.
* `TauCeti.isEquivalent_coulombEnergyF_atTop`: `f(ε, ℓ; r) ∼ (2r)^{ℓ+1}/(2ℓ + 1)!` as `ℓ → ∞`.

## References

* *NIST Digital Library of Mathematical Functions*, [§33.18](https://dlmf.nist.gov/33.18),
  33.18.1.

The coefficient bound and the asymptotic form are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Coulomb/Energy/Recurrence.lean`
(`abs_coulombAlpha_succ_le`, `norm_coulombEnergyF_div_sub_one_le`,
`coulombEnergyF_isEquivalent_atTop`).
-/

public section

noncomputable section

open Filter Asymptotics
open scoped Nat Topology

namespace TauCeti

/-- One step of the recurrence of the coefficients: bounds `|α_k| k! ≤ A c^k` and
`|α_{k+1}| (k + 1)! ≤ A c^{k+1}` with `c = 2 + |ε|` give
`|α_{k+2}| (k + 1)! (k + 2ℓ + 3) ≤ A c^{k+2}`. -/
private theorem abs_coulombEnergyCoeff_add_two_mul_le {ε A : ℝ} {ℓ k : ℕ}
    (h₀ : |coulombEnergyCoeff ε ℓ k| * k ! ≤ A * (2 + |ε|) ^ k)
    (h₁ : |coulombEnergyCoeff ε ℓ (k + 1)| * (k + 1)! ≤ A * (2 + |ε|) ^ (k + 1)) :
    |coulombEnergyCoeff ε ℓ (k + 2)| * (k + 1)! * (k + 2 * ℓ + 3) ≤ A * (2 + |ε|) ^ (k + 2) := by
  have hε := abs_nonneg ε
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans h₀) (by positivity)
  have hrec : ((k : ℝ) + 2) * (k + 2 * ℓ + 3) * |coulombEnergyCoeff ε ℓ (k + 2)| ≤
      2 * |coulombEnergyCoeff ε ℓ (k + 1)| + |ε| * |coulombEnergyCoeff ε ℓ k| := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ ((k : ℝ) + 2) * (k + 2 * ℓ + 3) by positivity), ← abs_mul,
      show ((k : ℝ) + 2) * (k + 2 * ℓ + 3) * coulombEnergyCoeff ε ℓ (k + 2) =
        -(2 * coulombEnergyCoeff ε ℓ (k + 1) + ε * coulombEnergyCoeff ε ℓ k) by
        linear_combination coulombEnergyCoeff_recurrence ε ℓ k, abs_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_two])
  have hfac : (((k + 1)! : ℕ) : ℝ) = (k + 1) * k ! := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hc : 2 * (2 + |ε|) + |ε| * (k + 1) ≤ (k + 2) * (2 + |ε|) ^ 2 := by
    nlinarith [mul_nonneg hε (Nat.cast_nonneg (α := ℝ) k), mul_nonneg hε hε,
      mul_nonneg (mul_nonneg hε hε) (Nat.cast_nonneg (α := ℝ) k)]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k + 2 by positivity)
  calc ((k : ℝ) + 2) * (|coulombEnergyCoeff ε ℓ (k + 2)| * (k + 1)! * (k + 2 * ℓ + 3))
      = ((k : ℝ) + 2) * (k + 2 * ℓ + 3) * |coulombEnergyCoeff ε ℓ (k + 2)| * (k + 1)! := by ring
    _ ≤ (2 * |coulombEnergyCoeff ε ℓ (k + 1)| + |ε| * |coulombEnergyCoeff ε ℓ k|) * (k + 1)! := by
        gcongr
    _ = 2 * (|coulombEnergyCoeff ε ℓ (k + 1)| * (k + 1)!) +
          |ε| * (k + 1) * (|coulombEnergyCoeff ε ℓ k| * k !) := by
        rw [hfac]
        ring
    _ ≤ 2 * (A * (2 + |ε|) ^ (k + 1)) + |ε| * (k + 1) * (A * (2 + |ε|) ^ k) := by gcongr
    _ = A * (2 + |ε|) ^ k * (2 * (2 + |ε|) + |ε| * (k + 1)) := by ring
    _ ≤ A * (2 + |ε|) ^ k * ((k + 2) * (2 + |ε|) ^ 2) := by gcongr
    _ = (k + 2) * (A * (2 + |ε|) ^ (k + 2)) := by ring

/-- `α₀ > 0`. -/
private theorem coulombEnergyCoeff_zero_pos (ε : ℝ) (ℓ : ℕ) : 0 < coulombEnergyCoeff ε ℓ 0 := by
  rw [coulombEnergyCoeff_zero]
  positivity

/-- `|α₁| (ℓ + 1) = α₀`. -/
private theorem abs_coulombEnergyCoeff_one_mul (ε : ℝ) (ℓ : ℕ) :
    |coulombEnergyCoeff ε ℓ 1| * ((ℓ : ℝ) + 1) = coulombEnergyCoeff ε ℓ 0 := by
  rw [← abs_of_pos (show (0 : ℝ) < (ℓ : ℝ) + 1 by positivity), ← abs_mul, mul_comm,
    coulombEnergyCoeff_one_mul, abs_neg, abs_of_pos (coulombEnergyCoeff_zero_pos ε ℓ)]

/-- `|α_k| k! ≤ α₀ (2 + |ε|)^k`, uniformly in `ℓ`. -/
private theorem abs_coulombEnergyCoeff_mul_factorial_le (ε : ℝ) (ℓ k : ℕ) :
    |coulombEnergyCoeff ε ℓ k| * k ! ≤ coulombEnergyCoeff ε ℓ 0 * (2 + |ε|) ^ k := by
  have hA := coulombEnergyCoeff_zero_pos ε ℓ
  induction k using Nat.twoStepInduction with
  | zero => rw [abs_of_pos hA, Nat.factorial_zero, Nat.cast_one, pow_zero]
  | one =>
    rw [Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    calc |coulombEnergyCoeff ε ℓ 1| ≤ |coulombEnergyCoeff ε ℓ 1| * ((ℓ : ℝ) + 1) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
      _ = coulombEnergyCoeff ε ℓ 0 := abs_coulombEnergyCoeff_one_mul ε ℓ
      _ ≤ coulombEnergyCoeff ε ℓ 0 * (2 + |ε|) :=
          le_mul_of_one_le_right hA.le (by linarith [abs_nonneg ε])
  | more k ih₀ ih₁ =>
    have hfac : (((k + 2)! : ℕ) : ℝ) ≤ (k + 1)! * ((k : ℝ) + 2 * ℓ + 3) := by
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    calc |coulombEnergyCoeff ε ℓ (k + 2)| * (k + 2)!
        ≤ |coulombEnergyCoeff ε ℓ (k + 2)| * ((k + 1)! * ((k : ℝ) + 2 * ℓ + 3)) :=
          mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
      _ = |coulombEnergyCoeff ε ℓ (k + 2)| * (k + 1)! * (k + 2 * ℓ + 3) := by ring
      _ ≤ _ := abs_coulombEnergyCoeff_add_two_mul_le ih₀ ih₁

/-- `|α_{k+1}| k! (ℓ + 1) ≤ α₀ (2 + |ε|)^{k+1}`: the coefficients after the first are smaller than
`α₀` by a factor `ℓ + 1`. -/
private theorem abs_coulombEnergyCoeff_succ_mul_le (ε : ℝ) (ℓ k : ℕ) :
    |coulombEnergyCoeff ε ℓ (k + 1)| * k ! * (ℓ + 1) ≤
      coulombEnergyCoeff ε ℓ 0 * (2 + |ε|) ^ (k + 1) := by
  have hA := coulombEnergyCoeff_zero_pos ε ℓ
  rcases k with _ | k
  · rw [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one,
      abs_coulombEnergyCoeff_one_mul]
    exact le_mul_of_one_le_right hA.le (by linarith [abs_nonneg ε])
  · refine le_trans ?_ (abs_coulombEnergyCoeff_add_two_mul_le
      (abs_coulombEnergyCoeff_mul_factorial_le ε ℓ k)
      (abs_coulombEnergyCoeff_mul_factorial_le ε ℓ (k + 1)))
    exact mul_le_mul_of_nonneg_left
      (by linarith [Nat.cast_nonneg (α := ℝ) ℓ, Nat.cast_nonneg (α := ℝ) k]) (by positivity)

/-- The regular Coulomb function differs from its leading term `(2r)^{ℓ+1}/(2ℓ + 1)!` by at most
that term times `c|r| e^{c|r|}/(ℓ + 1)`, with `c = 2 + |ε|`. -/
theorem abs_coulombEnergyF_sub_le (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    |coulombEnergyF ε ℓ r - (2 * r) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)| ≤
      (2 * |r|) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) *
        ((2 + |ε|) * |r| * Real.exp ((2 + |ε|) * |r|) / (ℓ + 1)) := by
  have ha := (hasSum_nat_add_iff' 1).2 (summable_coulombEnergyCoeff_mul_pow_real ε ℓ r).hasSum
  rw [Finset.sum_range_one, pow_zero, mul_one] at ha
  have he : HasSum (fun k : ℕ ↦ ((2 + |ε|) * |r|) ^ k / (k ! : ℝ))
      (Real.exp ((2 + |ε|) * |r|)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((2 + |ε|) * |r|)
  have hexp := he.mul_left (coulombEnergyCoeff ε ℓ 0 * ((2 + |ε|) * |r|) / (ℓ + 1))
  have hb := ha.norm_le_of_bounded hexp fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |coulombEnergyCoeff ε ℓ (k + 1)| * |r| ^ (k + 1)
        = |coulombEnergyCoeff ε ℓ (k + 1)| * k ! * (ℓ + 1) *
            (|r| ^ (k + 1) / (k ! * ((ℓ : ℝ) + 1))) := by
          field_simp
      _ ≤ coulombEnergyCoeff ε ℓ 0 * (2 + |ε|) ^ (k + 1) *
            (|r| ^ (k + 1) / (k ! * ((ℓ : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (abs_coulombEnergyCoeff_succ_mul_le ε ℓ k) (by positivity)
      _ = coulombEnergyCoeff ε ℓ 0 * ((2 + |ε|) * |r|) / (ℓ + 1) *
            (((2 + |ε|) * |r|) ^ k / k !) := by
          rw [mul_pow]
          field_simp
          ring
  rw [Real.norm_eq_abs] at hb
  rw [show coulombEnergyF ε ℓ r - (2 * r) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) =
      r ^ (ℓ + 1) * (∑' k : ℕ, coulombEnergyCoeff ε ℓ k * r ^ k - coulombEnergyCoeff ε ℓ 0) by
    rw [coulombEnergyF_def, coulombEnergyCoeff_zero, mul_pow]
    ring, abs_mul, abs_pow]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [coulombEnergyCoeff_zero, mul_pow]
  ring

/-- **The regular Coulomb function for large `ℓ`** (DLMF 33.18.1): for fixed real `ε` and `r`,
`f(ε, ℓ; r) ∼ (2r)^{ℓ+1}/(2ℓ + 1)!` as `ℓ → ∞`. (At `r = 0` both sides vanish.) -/
theorem isEquivalent_coulombEnergyF_atTop (ε r : ℝ) :
    (fun ℓ : ℕ ↦ coulombEnergyF ε ℓ r) ~[atTop]
      fun ℓ : ℕ ↦ (2 * r) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) := by
  refine isLittleO_iff.2 fun c hc ↦ ?_
  have h := (tendsto_const_div_atTop_nhds_zero_nat
    ((2 + |ε|) * |r| * Real.exp ((2 + |ε|) * |r|))).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h.eventually (Iic_mem_nhds hc)] with ℓ hℓ
  have hℓ' : (2 + |ε|) * |r| * Real.exp ((2 + |ε|) * |r|) / ((ℓ : ℝ) + 1) ≤ c := by
    simpa only [Function.comp_apply, Set.mem_Iic, Nat.cast_add, Nat.cast_one] using hℓ
  calc ‖coulombEnergyF ε ℓ r - (2 * r) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)‖
      ≤ (2 * |r|) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) *
          ((2 + |ε|) * |r| * Real.exp ((2 + |ε|) * |r|) / (ℓ + 1)) :=
        abs_coulombEnergyF_sub_le ε ℓ r
    _ ≤ (2 * |r|) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ) * c := by gcongr
    _ = c * ‖(2 * r) ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℝ)‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_two, Nat.abs_cast, mul_comm]

end TauCeti
