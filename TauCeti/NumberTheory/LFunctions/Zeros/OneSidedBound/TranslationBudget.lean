/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.ThetaLift.TranslationCoefficients
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GenusBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.AuxiliaryReductionOrder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# The coefficient budget for expanding a glued theta datum

Expanding gluing multiplies the coefficient mass by at most the number of residue choices.
The auxiliary prime window bounds the input mass, and the level-prime window bounds the
number of choices. Together these give the exponential budget used to estimate the composite
lift at infinity.

The budget is that of `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` in
`New/UpperBound/Divisibility/ChainDatumExpansion.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open Finsupp NumberField Real TauCeti.ThetaLift

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "f" => Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
local notation "m" => (2 : ℕ) ^ D.e
local notation "r" => (3 : ℕ) ^ D.e'
local notation "M" => D.p₀ * D.p₁

private theorem translation_log_budget {n : ℕ} (hn : n ≤ 2 * (r + 1 - m + m * (5 * r + 1))) :
    ↑(3 * f * m * n ^ 2 : ℕ) * log (M : ℕ) +
      ↑(f * (m / 2) * n : ℕ) * log D.N ≤ (x : ℝ) ^ 60 := by
  have hL : 64 ≤ log (D.b : ℝ) := D.sixty_four_le_log_b
  have hLx : log (D.b : ℝ) ≤ x := by
    refine le_trans (le_self_pow₀ (by linarith) (by decide : (100 : ℕ) ≠ 0)) D.log_b_pow_le
  have hx : (64 : ℝ) ≤ x := hL.trans hLx
  have hm : (m : ℝ) ≤ x := by exact_mod_cast D.chainLength_le_cutoff
  have hfn := D.place_count_mul_rank_sq_le hn
  have hterm₁ : (↑(3 * f * m * n ^ 2 : ℕ) : ℝ) ≤ 3 * (x : ℝ) ^ 27 := by
    push_cast
    calc
      _ = 3 * (f * (n : ℝ) ^ 2) * (m : ℝ) := by ring
      _ ≤ 3 * (x : ℝ) ^ 26 * x := by gcongr
      _ = _ := by ring
  have hterm₂ : (↑(f * (m / 2) * n : ℕ) : ℝ) ≤ (x : ℝ) ^ 27 := by
    have hhalf : ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m 2
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) n
    push_cast
    calc
      _ ≤ f * (m : ℝ) * (n : ℝ) ^ 2 := by gcongr
      _ = (f * (n : ℝ) ^ 2) * (m : ℝ) := by ring
      _ ≤ (x : ℝ) ^ 26 * x := by gcongr
      _ = _ := by ring
  have hM : log (M : ℕ) ≤ 22 * (x : ℝ) := D.log_auxiliaryModulus_le.trans (by gcongr)
  have hN : log (D.N : ℝ) ≤ 30 * (x : ℝ) ^ 2 := by
    have h := D.log_levelPrime_le
    rw [sq]
    exact h.trans (by rw [mul_assoc]; gcongr; exact_mod_cast D.chainLength_le_cutoff)
  calc
    _ ≤ 3 * (x : ℝ) ^ 27 * (22 * x) + (x : ℝ) ^ 27 * (30 * (x : ℝ) ^ 2) := by
      gcongr
    _ = 66 * (x : ℝ) ^ 28 + 30 * (x : ℝ) ^ 29 := by ring
    _ ≤ 96 * (x : ℝ) ^ 29 := by
      have := pow_le_pow_right₀ (by linarith : 1 ≤ (x : ℝ)) (by decide : 28 ≤ (29 : ℕ))
      linarith
    _ ≤ (x : ℝ) ^ 31 := by
      rw [show (31 : ℕ) = 2 + 29 by decide, pow_add]
      gcongr
      nlinarith only [sq_nonneg ((x : ℝ) - 64), hx]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

/-- The total coefficient mass of `gluedTranslationCoeffs s z c` after applying `σ` is at most
`exp (x ^ 60)` if the number of gluing choices is at most `N ^ (f * (m / 2) * n)`, the input
coefficient mass after applying `σ` is at most `(p₀ * p₁) ^ (3 * f * m * n ^ 2)`, and the rank `n`
is at most `2 * (r + 1 - m + m * (5 * r + 1))`. Here `f` counts the infinite places of the host
field, `m` is the chain length, and `r = 3 ^ e'`. -/
theorem sum_norm_gluedTranslationCoeffs_le_exp {J X A B : Type*} [Add X]
    [AddCommMonoid A] [SeminormedAddCommGroup B] {n : ℕ}
    (hn : n ≤ 2 * (r + 1 - m + m * (5 * r + 1)))
    (s : Finset J) (z : J → X) (c : X →₀ A) (σ : A →+ B)
    (hs : s.card ≤ D.N ^ (f * (m / 2) * n))
    (hc : (c.sum fun _ a ↦ ‖σ a‖) ≤ ((M : ℕ) : ℝ) ^ (3 * f * m * n ^ 2)) :
    ((gluedTranslationCoeffs s z c).sum fun _ a ↦ ‖σ a‖) ≤ exp ((x : ℝ) ^ 60) := by
  let ν := f * (m / 2) * n
  let μ := 3 * f * m * n ^ 2
  have hM : 0 < (M : ℕ) := Nat.mul_pos D.prime_p₀.pos D.prime_p₁.pos
  have hM' : (0 : ℝ) < (M : ℕ) := Nat.cast_pos.mpr hM
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.prime_N.pos
  calc
    _ ≤ (s.card : ℝ) * c.sum fun _ a ↦ ‖σ a‖ := by
      have h := sum_norm_gluedTranslationCoeffs_le s z (mapRange σ σ.map_zero c)
      rw [← mapRange_gluedTranslationCoeffs, sum_mapRange_index (fun _ ↦ norm_zero),
        sum_mapRange_index (fun _ ↦ norm_zero)] at h
      exact h
    _ ≤ (D.N : ℝ) ^ ν * ((M : ℕ) : ℝ) ^ μ :=
      mul_le_mul (by exact_mod_cast hs) hc
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = exp ((μ : ℝ) * log (M : ℕ) + (ν : ℝ) * log D.N) := by
      rw [exp_add, exp_natCast_mul, exp_natCast_mul, exp_log hM', exp_log hN]
      exact mul_comm _ _
    _ ≤ _ := exp_le_exp.mpr (D.translation_log_budget hn)

end TauCeti.OneSidedBound.AdmissibleData
