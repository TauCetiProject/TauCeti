/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Admissible.Data
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LogCard
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GenusBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# The logarithmic cost of projecting theta lifts

In estimates for the group-order-scaled good projector, a uniform bound on squared norms
of translates costs at most the fourth power of the order of the finite reduction group.
Summing over target classes introduces one further factor, the number of classes. At the two
auxiliary primes the product of residue-field sizes is `(p₀ * p₁)^f`, where `f` counts the
infinite places of the cyclotomic host. This gives a common budget for both factors at the
initial cutoff.

The cost comparison is the one used by `New.Data.normSqAt_goodProjTranslate_le` in
[`New/UpperBound/Size/ArchimedeanSize.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open NumberField Real
open scoped BigOperators MatrixGroups NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

/-- If the number of classes is at most `exp(x^30)` and the product of auxiliary residue sizes
is at most `(p₀ * p₁)^f`, the class count and the fourth power of the order of the rank-`r`
reduction group together cost at most `x^99` in the exponent. Here `r = 3 ^ D.e'` is the
target rank. The coefficient rings need not be fields. -/
theorem log_classCount_add_four_mul_log_reductionOrder_le {P : Parameters}
    {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {ι : Type*} [Fintype ι] (R : ι → Type*) [∀ i, Semiring (R i)] [∀ i, Finite (R i)]
    {c : ℕ} (hc : (c : ℝ) ≤ exp ((x : ℝ) ^ 30))
    (hres : (∏ i, Nat.card (R i)) ≤
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace (P.hostField (22 * D.e)))) :
    log (c : ℝ) + 4 * log (Nat.card (∀ i, GL (Fin (3 ^ D.e')) (R i))) ≤ (x : ℝ) ^ 99 := by
  let f := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
  let r := (3 : ℕ) ^ D.e'
  have hL := D.sixty_four_le_log_b
  have hxb : 88 * log (D.b : ℝ) ≤ x := calc
    _ ≤ log (D.b : ℝ) ^ 3 := by
      rw [pow_succ (log (D.b : ℝ)) 2]
      gcongr
      exact (by norm_num : (88 : ℝ) ≤ 64 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hL _)
    _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ x := D.log_b_pow_le
  have hx : (2 : ℝ) ≤ x := by linarith
  have hfr : (f : ℝ) * (r : ℝ) ^ 2 ≤ (x : ℝ) ^ 26 := by
    refine D.place_count_mul_rank_sq_le ?_
    have hm : 0 < (2 : ℕ) ^ D.e := by positivity
    have hrm := Nat.le_mul_of_pos_left (5 * (3 : ℕ) ^ D.e' + 1) hm
    omega
  have hM : log ((D.p₀ * D.p₁ : ℕ) : ℝ) ≤ 22 * log (D.b : ℝ) := by
    have hle : D.p₀ * D.p₁ ≤ D.b ^ 22 := by
      simpa only [← pow_add] using Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2
    have hpos : 0 < ((D.p₀ * D.p₁ : ℕ) : ℝ) := Nat.cast_pos.mpr
      (Nat.mul_pos D.prime_p₀.pos D.prime_p₁.pos)
    simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using
      log_le_log hpos (Nat.cast_le.mpr hle)
  have hprod : log (∏ i, (Nat.card (R i) : ℝ)) ≤ (f : ℝ) * (22 * log (D.b : ℝ)) := by
    have hpos : 0 < ∏ i, (Nat.card (R i) : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr Nat.card_pos
    rw [← Nat.cast_prod] at hpos ⊢
    refine (log_le_log hpos (Nat.cast_le.mpr hres)).trans ?_
    rw [Nat.cast_pow, log_pow]
    exact mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg f)
  have hG : 4 * log (Nat.card (∀ i, GL (Fin r) (R i))) ≤ (x : ℝ) ^ 27 := calc
    _ ≤ 4 * ((r : ℝ) ^ 2 * ((f : ℝ) * (22 * log (D.b : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Nat.card_fin] using (log_natCard_pi_GL_le (n := Fin r) R).trans
        (mul_le_mul_of_nonneg_left hprod (by positivity))
    _ = ((f : ℝ) * (r : ℝ) ^ 2) * (88 * log (D.b : ℝ)) := by ring
    _ ≤ (x : ℝ) ^ 26 * x := by gcongr
    _ = (x : ℝ) ^ 27 := (pow_succ (x : ℝ) 26).symm
  have hlogc : log (c : ℝ) ≤ (x : ℝ) ^ 30 := by
    rcases c.eq_zero_or_pos with rfl | hc₀
    · simp
    · exact (log_le_log (Nat.cast_pos.mpr hc₀) hc).trans_eq (log_exp _)
  calc
    _ ≤ 2 * (x : ℝ) ^ 30 := by
      linarith only [hlogc, hG,
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ x) (by decide : 27 ≤ 30)]
    _ ≤ (x : ℝ) ^ 31 := by
      rw [pow_succ' (x : ℝ) 30]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ (x : ℝ) ^ 99 := pow_le_pow_right₀ (by linarith) (by decide)

end TauCeti.OneSidedBound.AdmissibleData
