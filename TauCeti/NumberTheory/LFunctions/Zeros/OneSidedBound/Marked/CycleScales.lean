/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Basic
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.LargeDegree
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CycleBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget

/-!
# Degree bounds for marked Frobenius cycles on admissible data

The edge Hecke estimate uses a lower bound on the residue size of a Frobenius cycle and an
upper bound on the product of its interpolation and logarithmic costs. On admissible data
both bounds follow from the two cutoffs, the dyadic and ternary ranks, and the number of
infinite places of the actual cyclotomic host. Only the prime range and the bounds on the
cycle length, step exponent and number of letters remain as inputs.

The second cutoff raised to `3 * l₀ ^ 2` is at most the square root of the larger cutoff, so a
step-size factor `(p ^ j) ^ (3 * Nat.clog p (2 ^ e))` with `p ≤ x₁` and `j ≤ l₀` is too.

The numerical conditions are those of `New.Data.isLargeDegree_of_le_card` in
`New/UpperBound/Divisibility/MarkOperator.lean` and `New.Data.x₁_pow_le_sqrt_b` in
`New/Reduction/Data/Sizes.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
`72fead1`. The cutoff-power and step-size bounds started from TauCetiProject/TauCeti#49989 by
sqrt-of-2.
-/

public section

open Real NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}

/-- The power separation of the two cutoffs gives `log x₁ ≥ 35`. -/
private theorem thirty_five_le_log_x₁ (D : AdmissibleData P vacuumBound x) :
    35 ≤ log (D.x₁ : ℝ) := by
  have hx : (3 : ℝ) ≤ x := by linarith [D.sixty_four_le_log_b, D.log_b_le_cutoff]
  have hcut : (x : ℝ) ^ (10 ^ 6 : ℕ) ≤ D.x₁ := by exact_mod_cast D.pow_x_le_x₁
  have hlog : 1 ≤ log (x : ℝ) := (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans hx)
  have hsep := le_log_of_pow_le (by linarith) hcut
  push_cast at hsep
  linarith

/-- The second cutoff raised to `3 * l₀ ^ 2` is at most the square root of the larger
cutoff. -/
theorem x₁_pow_l₀_le_sqrt_b (D : AdmissibleData P vacuumBound x) :
    (D.x₁ : ℝ) ^ (3 * l₀ (22 * D.e) ^ 2) ≤ √(D.b : ℝ) :=
  cutoff_pow_l₀_le_sqrt (Nat.cast_pos.mpr D.x₁_pos) D.thirty_five_le_log_x₁
    (towerExponent_le_log_cutoff D.pow_x_le_x₁ D.exponent_le) (Nat.cast_pos.mpr D.b_pos)
    D.log_x₁_pow_le

/-- For a marked-cycle step `p ^ j` with `p` at most the second cutoff and `j ≤ l₀`, the
step-size factor in the Hecke degree condition is at most the square root of `b`. -/
theorem step_size_pow_le_sqrt_b (D : AdmissibleData P vacuumBound x) {p j : ℕ}
    (hp : p ≤ D.x₁) (hj : j ≤ l₀ (22 * D.e)) :
    ((p : ℝ) ^ j) ^ (3 * Nat.clog p (2 ^ D.e)) ≤ √(D.b : ℝ) :=
  (step_size_pow_le_cutoff_pow (Nat.one_le_cast.mpr D.x₁_pos) (Nat.cast_le.mpr hp) hj
    (clog_chainLength_le_l₀ p D.e)).trans D.x₁_pow_l₀_le_sqrt_b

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
  have hm : (x : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast D.chainLength_sq_mem.1
  have hm' : (m : ℝ) ^ 2 ≤ 4 * (x : ℝ) := by exact_mod_cast D.chainLength_sq_mem.2
  have hx₄ : 4 ≤ x := (by decide : (4 : ℕ) ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  have hlog : 1 ≤ log (D.b : ℝ) := (by norm_num : (1 : ℝ) ≤ 64).trans D.sixty_four_le_log_b
  have hlarge : log (D.b : ℝ) ^ 8 ≤ x :=
    (pow_le_pow_right₀ hlog (by decide : 8 ≤ 100)).trans D.log_b_pow_le
  have hcut : (x : ℝ) ^ 235 ≤ D.x₁ := by
    exact_mod_cast (pow_le_pow_right₀ (by omega : 1 ≤ x) (by decide : 235 ≤ 10 ^ 6)).trans
      D.pow_x_le_x₁
  have hk : k ∈ Set.Icc (x ^ 3) (x ^ 6) :=
    sourceRank_mem_Icc hx₄ D.chainLength_le_cutoff D.rank_mem.1 D.rank_mem.2
  exact OneSidedBound.frobenius_cycle_degree_bounds hcut (by exact_mod_cast D.b_pos)
    D.log_x₁_pow_le hlarge hm hm' (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
    D.host_place_count_le hn hp
    (by exact_mod_cast hp₁) hj hlen

/-- **Large-degree condition on admissible data.** Any Frobenius cycle `T` satisfying the
admissible-data numerical bounds (`3 ≤ T.p ≤ D.x₁`, `T.e ≤ D.ceilLogLifts T.p`,
`2 ^ D.e ≤ T.e * N`, and `N ≤ f`) satisfies `IsLargeDegree` for the source rank
`3 ^ D.e' + 1 - 2 ^ D.e`, degree `x * D.b`, block size `D.ceilLogLifts T.p`, and proportion
`1 / ((2 ^ D.e) ^ 2 * f)`. Here `f = Fintype.card (InfinitePlace (P.hostField (22 * D.e)))` is the
number of infinite places of the cyclotomic host of `D`. This repackages
`frobenius_cycle_degree_bounds`. -/
theorem isLargeDegree_of_frobeniusCycle (D : AdmissibleData P vacuumBound x) {W R : Type*}
    [CommRing W] [IsLocalRing W] [CommRing R] {N : ℕ} (T : FrobeniusCycle W R N)
    (hp3 : 3 ≤ T.p) (hp₁ : T.p ≤ D.x₁) (he : T.e ≤ D.ceilLogLifts T.p)
    (hlen : 2 ^ D.e ≤ T.e * N) (hN : N ≤ Fintype.card (InfinitePlace (P.hostField (22 * D.e)))) :
    T.IsLargeDegree (3 ^ D.e' + 1 - 2 ^ D.e) (x * D.b) (D.ceilLogLifts T.p)
      (1 / ((2 ^ D.e : ℝ) ^ 2 * Fintype.card (InfinitePlace (P.hostField (22 * D.e))))) := by
  have he' : T.e ≤ Nat.clog T.p (2 ^ D.e) := by rwa [← D.ceilLogLifts_def]
  obtain ⟨hr, hrk, hθ, hq, hbound⟩ := D.frobenius_cycle_degree_bounds hp3 hp₁ he' hlen hN
  have hqT : (T.q : ℝ) = (T.p : ℝ) ^ (T.e * N) := by
    rw [T.q_def, T.P_def, ← pow_mul, Nat.cast_pow]
  have hPT : (T.P : ℝ) = (T.p : ℝ) ^ T.e := by
    rw [T.P_def, Nat.cast_pow]
  rw [D.ceilLogLifts_def]
  refine ⟨hr, hrk, by simpa using hθ.1, by simpa using hθ.2, ?_, ?_⟩
  · exact_mod_cast (by simpa only [Nat.cast_mul, ← hqT] using hq :
      ((x * D.b : ℕ) : ℝ) ^ 4 ≤ (T.q : ℝ))
  · simpa only [hqT, hPT, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- **Large-degree condition at an exceptional prime.** If `p ≤ D.x₁` is exceptional and `T` is a
Frobenius cycle with `T.p = p`, `T.e = o₀(p)`, and `orderOf (u(-p)) = o₀(p) * N`, then `T`
satisfies `IsLargeDegree` for the source rank `3 ^ D.e' + 1 - 2 ^ D.e`, degree `x * D.b`, block
size `D.ceilLogLifts p`, and proportion `1 / ((2 ^ D.e) ^ 2 * f)`, where
`f = Fintype.card (InfinitePlace (P.hostField (22 * D.e)))` is the number of infinite places of the
cyclotomic host of `D`. This specializes `isLargeDegree_of_frobeniusCycle`. -/
theorem IsExceptional.isLargeDegree_of_frobeniusCycle {D : AdmissibleData P vacuumBound x}
    {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {p N : ℕ} (h : D.IsExceptional p)
    (hp₁ : p ≤ D.x₁) (T : FrobeniusCycle W R N) (hTp : T.p = p) (hTe : T.e = P.o₀ p)
    (h_order : orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) = P.o₀ p * N) :
    T.IsLargeDegree (3 ^ D.e' + 1 - 2 ^ D.e) (x * D.b) (D.ceilLogLifts p)
      (1 / ((2 ^ D.e : ℝ) ^ 2 * Fintype.card (InfinitePlace (P.hostField (22 * D.e))))) := by
  have hp : p.Prime := hTp ▸ T.prime
  have hp3 : 3 ≤ T.p := hTp.symm ▸ (by decide : 3 ≤ 11).trans
    (P.eleven_le_of_legendreSym_ne_one hp.ne_zero h.legendreSym_ne_one)
  have hlen : 2 ^ D.e ≤ T.e * N := by
    rw [hTe, ← h_order]
    exact Nat.le_of_dvd (orderOf_pos _) (h.two_pow_dvd_orderOf_placeOfInt hp)
  have hN_le : N ≤ Fintype.card (InfinitePlace (P.hostField (22 * D.e))) := by
    have hle : N ≤ orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) := by
      rw [h_order]
      exact Nat.le_mul_of_pos_left N h.odd_o₀.pos
    have hcard : Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ =
        Fintype.card (InfinitePlace (P.hostField (22 * D.e))) :=
      (Fintype.card_congr (P.hostPlaceEquiv (22 * D.e))).symm
    exact hle.trans (orderOf_le_card_univ.trans_eq hcard)
  rw [← hTp]
  exact D.isLargeDegree_of_frobeniusCycle T hp3 (hTp.symm ▸ hp₁)
    (by rw [hTp, hTe]; exact h.o₀_le_ceilLogLifts) hlen hN_le

end TauCeti.OneSidedBound.AdmissibleData
