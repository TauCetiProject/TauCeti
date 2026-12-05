/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Factorization

/-!
# The global denominator budget for theta lifts

The primewise clearing loss includes the local defect, the twist allowance, the denominator
error, and the prime multiplicity of the reduction-group order. The class sum for rank-one
lifts adds one further multiplicity. The logarithmic scale pays for the local defect, while
the separation of the two cutoff scales absorbs all the polynomial-sized subtotals.

The budget and its summands are those in `New.Selmer.sum_clearingBound_add_padicValNat_le`,
`grh/src/New/Congruences/FitTwistsExist.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Congruences/FitTwistsExist.lean
-/

public section

open Real

namespace TauCeti.ThetaLift

private theorem polynomial_clearing_cost_le {x r : ℝ} (hx : 2 ≤ x) (hr : r ≤ x ^ 7) :
    (1 + 10 * r) * x ^ 999 + x ^ 4000 + x ^ 32 + x ^ 30 ≤ x ^ 4002 := by
  have hm (i j : ℕ) (h : i ≤ j) : x ^ i ≤ x ^ j :=
    pow_le_pow_right₀ (by linarith) h
  have hx₀ : 0 ≤ x := by linarith
  have h₄ : (16 : ℝ) ≤ x ^ 4 := by
    exact (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hx _)
  have hc : 1 + 10 * r ≤ x ^ 11 := by
    have h₇ : 1 ≤ x ^ 7 := one_le_pow₀ (by linarith)
    rw [show (11 : ℕ) = 4 + 7 by decide, pow_add]
    nlinarith only [hr, h₇, mul_le_mul_of_nonneg_right h₄ (pow_nonneg hx₀ 7)]
  have ht : (1 + 10 * r) * x ^ 999 ≤ x ^ 4000 := by
    calc
      _ ≤ x ^ 11 * x ^ 999 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = x ^ 1010 := by rw [← pow_add]
      _ ≤ _ := hm _ _ (by decide)
  have h₂ : (4 : ℝ) ≤ x ^ 2 := by nlinarith
  rw [show (4002 : ℕ) = 2 + 4000 by decide, pow_add]
  linarith only [ht, hm 32 4000 (by decide), hm 30 4000 (by decide),
    mul_le_mul_of_nonneg_right h₂ (pow_nonneg hx₀ 4000)]

private theorem mul_rank_polynomial_clearing_cost_le {x b m k : ℝ} (hx : 2 ≤ x)
    (hb : x ^ 4010 ≤ b) (hm : m ^ 2 ≤ 4 * x) (hk : 0 ≤ k) (hk' : k ≤ x ^ 7) :
    m * k * x ^ 4002 ≤ x * b := by
  have hx₀ : 0 ≤ x := by linarith
  have hm' : m ≤ x ^ 2 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (sq_nonneg x)
    refine hm.trans ?_
    calc
      4 * x ≤ x ^ 2 * x := by gcongr; nlinarith
      _ = x ^ 3 := by ring
      _ ≤ (x ^ 2) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ x ^ 2 * x ^ 7 * x ^ 4002 := by gcongr
    _ = x * x ^ 4010 := by rw [← pow_add, ← pow_add, ← pow_succ']
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hx₀

private theorem local_clearing_cost_le {x m L : ℝ} (hm : m ^ 2 ≤ 4 * x)
    (hL : exp 200 ≤ L) : 4 * 10 ^ 6 * exp 180 * m ^ 2 ≤ x * (L ^ 2 / 2) := by
  have h₀ : 0 ≤ x := by nlinarith only [hm, sq_nonneg m]
  have h25 : (32000000 : ℝ) ≤ exp 25 := by
    have h := one_add_div_pow_le_exp (m := 25) (x := 25) (by norm_num)
    norm_num at h
    linarith only [h]
  have h180 : exp 180 ≤ L := (exp_le_exp.mpr (by norm_num)).trans hL
  have h25' := h25.trans ((exp_le_exp.mpr (by norm_num : (25 : ℝ) ≤ 200)).trans hL)
  have hprod : 32000000 * exp 180 ≤ L ^ 2 := by
    rw [sq]
    exact mul_le_mul h25' h180 (by positivity) (by linarith)
  calc
    _ ≤ 4 * 10 ^ 6 * exp 180 * (4 * x) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = x * ((32000000 * exp 180) / 2) := by ring
    _ ≤ _ := by gcongr

/-- The local-defect, twist-allowance and denominator-error subtotals, together with the
valuations of the reduction-group order `nGL` and of the rank-one class count `hU`, fit the
chain denominator budget. Here `r` is the target rank, `k` the initial rank, `m` the chain length,
and `f` the number of infinite places. The twist allowance is charged with `1 + 2 * (5 * r)`.
The three local estimates are needed only on the finite set being summed. The two logarithmic
size bounds control the corresponding prime multiplicities on that same set. -/
theorem sum_clearingBound_add_factorization_le (S : Finset ℕ) (nGL hU : ℕ)
    (defect allowance err : ℕ → ℝ) {x b f m k r : ℝ}
    (hx : 2 ≤ x) (hb : x ^ 4010 ≤ b) (hL : exp 200 ≤ log b) (hf : 1 ≤ f)
    (hm₀ : 0 < m) (hk₀ : 0 < k) (hm : m ^ 2 ≤ 4 * x) (hkr : k ≤ r) (hr : r ≤ 3 * x ^ 5)
    (hdefect : ∑ p ∈ S, defect p * log p ≤ 4 * 10 ^ 6 * exp 180 * f * (m / k) * b * log b)
    (hallowance : ∑ p ∈ S, allowance p * log p ≤ x ^ 999)
    (herr : ∑ p ∈ S, err p * log p ≤ x ^ 4000)
    (hGL : log nGL ≤ x ^ 32) (hclass : log hU ≤ x ^ 30) :
    ∑ p ∈ S, ((defect p + (1 + 10 * r) * allowance p + err p + nGL.factorization p) * log p +
        (hU.factorization p : ℝ) * log p) ≤ f * (x * b) * log b ^ 3 / (m * k) := by
  have hr' : r ≤ x ^ 7 := by
    rw [show (7 : ℕ) = 2 + 5 by decide, pow_add]
    exact hr.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have hsum :
      ∑ p ∈ S, ((defect p + (1 + 10 * r) * allowance p + err p + nGL.factorization p) * log p +
          (hU.factorization p : ℝ) * log p) ≤ (∑ p ∈ S, defect p * log p) + x ^ 4002 := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have htw := mul_le_mul_of_nonneg_left hallowance (by linarith : 0 ≤ 1 + 10 * r)
    have hpoly := polynomial_clearing_cost_le hx hr'
    have hgrp := (sum_factorization_mul_log_le nGL S).trans hGL
    have hcls := (sum_factorization_mul_log_le hU S).trans hclass
    linarith only [htw, hpoly, hgrp, hcls, herr]
  have hmk : 0 < m * k := mul_pos hm₀ hk₀
  refine hsum.trans ((add_le_add_left hdefect _).trans ?_)
  apply (le_div_iff₀ hmk).2
  have hb₀ : 0 ≤ b := (pow_nonneg (by linarith) _).trans hb
  have hlog : 2 ≤ log b := by linarith only [add_one_le_exp 200, hL]
  have hlocal := mul_le_mul_of_nonneg_right (local_clearing_cost_le hm hL)
    (show 0 ≤ f * b * log b by positivity)
  have heq : 4 * 10 ^ 6 * exp 180 * f * (m / k) * b * log b * (m * k) =
      (4 * 10 ^ 6 * exp 180 * m ^ 2) * (f * b * log b) := by field_simp [hk₀.ne']
  have hpoly := mul_rank_polynomial_clearing_cost_le hx hb hm hk₀.le (hkr.trans hr')
  have hrest : x * b ≤ f * (x * b) * log b ^ 3 / 2 := by
    have hlog' : (2 : ℝ) ≤ log b ^ 3 := by
      exact (by norm_num : (2 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hlog _)
    calc
      _ ≤ f * (x * b) := le_mul_of_one_le_left (by positivity) hf
      _ ≤ _ := by rw [mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  rw [add_mul, heq, mul_comm (x ^ 4002)]
  calc
    _ ≤ x * (log b ^ 2 / 2) * (f * b * log b) + f * (x * b) * log b ^ 3 / 2 :=
      add_le_add hlocal (hpoly.trans hrest)
    _ = _ := by ring

end TauCeti.ThetaLift
