/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CycleBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# Degree bounds for marked Frobenius cycles on admissible data

The edge Hecke estimate uses a lower bound on the residue size of a Frobenius cycle and an
upper bound on the product of its interpolation and logarithmic costs. On admissible data
both bounds follow from the two cutoffs, the dyadic and ternary ranks, and the degree of the
actual cyclotomic host. Only the prime range and the bounds on the cycle length and step
remain as inputs.

The numerical conditions are those of `New.Data.isLargeDegree_of_le_card` in
`New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Real NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}

private theorem cycle_scale_bounds (D : AdmissibleData P vacuumBound x) :
    (max (10 ^ 12) (max (P.q₀ : ℝ) P.d)) ^ 4 ≤ x ∧ 4 ≤ x ∧ log (D.b : ℝ) ^ 8 ≤ x := by
  have hC := P.max_le_constantBound vacuumBound
  have hL := P.constantBound_le_log vacuumBound D.constant_le
  have hb : (64 : ℝ) ≤ log D.b := (le_max_left _ _).trans (hC.trans hL)
  have hlog : 10 ^ 12 * P.constantBound vacuumBound ≤ log (D.b : ℝ) :=
    D.constant_le.trans (log_le_self (by linarith))
  have hC₁ : 1 ≤ P.constantBound vacuumBound := (by norm_num : (1 : ℝ) ≤ 64).trans
    ((le_max_left _ _).trans hC)
  have hmax : max (10 ^ 12) (max (P.q₀ : ℝ) P.d) ≤ log (D.b : ℝ) :=
    max_le ((le_mul_of_one_le_right (by positivity) hC₁).trans hlog)
      (by simpa only [max_comm (P.q₀ : ℝ)] using (le_max_right _ _).trans (hC.trans hL))
  have h₈ := (pow_le_pow_right₀ (by linarith : 1 ≤ log (D.b : ℝ))
    (by decide : 8 ≤ 100)).trans D.log_b_pow_le
  have hx : (4 : ℝ) ≤ x := calc
    _ ≤ (64 : ℝ) ^ 8 := by norm_num
    _ ≤ log (D.b : ℝ) ^ 8 := by gcongr
    _ ≤ x := h₈
  refine ⟨(pow_le_pow_left₀ (by positivity) hmax 4).trans (le_trans ?_ h₈), ?_, h₈⟩
  · exact pow_le_pow_right₀ (by linarith) (by decide)
  · exact_mod_cast hx

/-- At the marked-prime scale, the residue size and the edge interpolation cost satisfy the
large-degree inequalities. Here `n` is the number of letters, `j` the step exponent, and `f`
is the number of infinite places of the cyclotomic host of `D`. The rank, cutoff, and field
bounds are consequences of `D`, not additional assumptions on the cycle. -/
theorem frobenius_cycle_degree_bounds (D : AdmissibleData P vacuumBound x) {p j n : ℕ}
    (hp : 3 ≤ p) (hp₁ : p ≤ D.x₁) (hj : j ≤ Nat.clog p (2 ^ D.e))
    (hlen : 2 ^ D.e ≤ j * n)
    (hn : n ≤ Fintype.card (InfinitePlace (P.hostField (22 * D.e)))) :
    let m := (2 : ℕ) ^ D.e
    let k := (3 : ℕ) ^ D.e' + 1 - m
    let f := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
    0 < Nat.clog p m ∧ 2 * Nat.clog p m ≤ k ∧ 1 / ((m : ℝ) ^ 2 * f) ∈ Set.Ioc 0 1 ∧
    ((x : ℝ) * D.b) ^ 4 ≤ (p : ℝ) ^ (j * n) ∧
    ((n : ℝ) * k * log ((p : ℝ) ^ (j * n)) / (1 / ((m : ℝ) ^ 2 * f))) ^ 5 *
      ((p : ℝ) ^ j) ^ (3 * Nat.clog p m) ≤ x * D.b := by
  intro m k f
  have hm : (x : ℝ) ≤ (m : ℝ) ^ 2 := by
    simpa only [m, Nat.cast_pow, Nat.cast_ofNat, sq_sqrt (Nat.cast_nonneg x)] using
      pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
  have htwo : (2 : ℝ) ^ 2 = 4 := by norm_num
  have hm' : (m : ℝ) ^ 2 ≤ 4 * (x : ℝ) := by
    simpa only [m, Nat.cast_pow, Nat.cast_ofNat, mul_pow, sq_sqrt (Nat.cast_nonneg x), htwo]
      using pow_le_pow_left₀ (by positivity) D.length_mem.2 2
  obtain ⟨hscale, hx₄, hlarge⟩ := D.cycle_scale_bounds
  have hcut : (x : ℝ) ^ 235 ≤ D.x₁ := by
    exact_mod_cast (pow_le_pow_right₀ (by omega : 1 ≤ x) (by decide : 235 ≤ 10 ^ 6)).trans
      D.pow_x_le_x₁
  have hkm : m ≤ x := D.chainLength_le_cutoff
  have hk : x ^ 3 ≤ k := by
    have hpow : x ^ 3 * x ≤ x ^ 5 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by omega) (by decide)
    have hmul : x ^ 3 + x ≤ x ^ 3 * x := by
      have h₁ : x ≤ x ^ 3 := Nat.le_self_pow (by decide) _
      have h₂ : 2 * x ^ 3 ≤ x ^ 3 * x := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left (x ^ 3) (by omega : 2 ≤ x)
      omega
    have hr := D.rank_mem.1
    dsimp only [k]
    omega
  have hk' : k ≤ x ^ 6 := by
    have hm₁ : 1 ≤ m := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
    have hr : (3 : ℕ) ^ D.e' ≤ 3 * x ^ 5 := D.rank_mem.2
    have hx₆ : 3 * x ^ 5 ≤ x ^ 6 := by
      rw [pow_succ' x 5]
      exact Nat.mul_le_mul_right _ (by omega)
    dsimp only [k]
    omega
  have hdyadic : (2 : ℝ) ^ (22 * D.e) ≤ 2 ^ 22 * (x : ℝ) ^ 11 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ) ^ 2) hm' 11
    have hexp : D.e * 2 * 11 = 22 * D.e := by omega
    have hpow : (4 : ℝ) ^ 11 = 2 ^ 22 := by norm_num
    simpa only [m, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul, hexp, hpow] using h
  have hf : (f : ℝ) ≤ (x : ℝ) ^ 12 := by
    have hq : (P.q₁ (22 * D.e) : ℝ) ≤ (P.d : ℝ) * P.q₁ (22 * D.e) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast P.prime_d.one_lt.le)
    have heq : f = (P.q₁ (22 * D.e)).totient :=
      (Fintype.card_congr (P.hostPlaceEquiv (22 * D.e))).trans (ZMod.card_units_eq_totient _)
    rw [heq]
    exact (Nat.cast_le.mpr (Nat.totient_le _)).trans (hq.trans
      (P.d_mul_q₁_le_pow_twelve hscale hdyadic))
  exact OneSidedBound.frobenius_cycle_degree_bounds hcut (by exact_mod_cast D.b_pos)
    D.log_x₁_pow_le hlarge hm hm' (by exact_mod_cast hk) (by exact_mod_cast hk') hf hn hp
    (by exact_mod_cast hp₁) hj hlen

end TauCeti.OneSidedBound.AdmissibleData
