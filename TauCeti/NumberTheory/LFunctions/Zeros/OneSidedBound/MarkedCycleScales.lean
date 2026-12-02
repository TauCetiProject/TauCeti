/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CycleBounds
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
  have hx₄ : 4 ≤ x := (by decide : (4 : ℕ) ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  have hlog : 1 ≤ log (D.b : ℝ) := (by norm_num : (1 : ℝ) ≤ 64).trans D.sixty_four_le_log_b
  have hlarge : log (D.b : ℝ) ^ 8 ≤ x :=
    (pow_le_pow_right₀ hlog (by decide : 8 ≤ 100)).trans D.log_b_pow_le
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
  exact OneSidedBound.frobenius_cycle_degree_bounds hcut (by exact_mod_cast D.b_pos)
    D.log_x₁_pow_le hlarge hm hm' (by exact_mod_cast hk) (by exact_mod_cast hk')
    D.host_place_count_le hn hp
    (by exact_mod_cast hp₁) hj hlen

end TauCeti.OneSidedBound.AdmissibleData
