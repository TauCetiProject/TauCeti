/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large degrees for Frobenius cycles

The degree in each letter must be large enough for the bound on the dimension of
forms whose Levi translates have bounded defect, but small enough for polynomial interpolation
over the residue field. `FrobeniusCycle.IsLargeDegree` records these two bounds and the range
of the parabolic rank and tolerance.

The size condition and the two edge estimates follow `New.FrobeniusCycle.IsLargeDegree`,
`New.FrobeniusCycle.IsLargeDegree.mul_degree_add_lt_P_pow` and
`New.FrobeniusCycle.IsLargeDegree.mul_defectThreshold_le_mul_degree`. The edge precision
follows `New.FrobeniusCycle.exists_isEdgeCondition`, which uses
`New.FrobeniusCycle.congruencePrecision`. These are in
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (`72fead1`).
-/

public section

open Real

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N : ℕ}

/-- The large-degree condition for forms of degree `n` in each letter, with `k` variables per
letter, parabolic rank `r`, and relative error tolerance `θ`. -/
structure IsLargeDegree (T : FrobeniusCycle W R N) (k n r : ℕ) (θ : ℝ) : Prop where
  /-- The first parabolic block is nonempty. -/
  rank_pos : 0 < r
  /-- The first parabolic block is no larger than the second. -/
  two_mul_rank_le : 2 * r ≤ k
  /-- The tolerance is positive. -/
  tolerance_pos : 0 < θ
  /-- The tolerance is at most one. -/
  tolerance_le_one : θ ≤ 1
  /-- The fourth power of the degree does not exceed the residue field size. -/
  degree_pow_le : n ^ 4 ≤ T.q
  /-- The degree absorbs the logarithmic and Frobenius factors in the dimension bound. -/
  le_degree : ((N : ℝ) * k * log T.q / θ) ^ 5 * (T.P : ℝ) ^ (3 * r) ≤ n

/-- The numerical conditions that characterize large degree. -/
theorem isLargeDegree_iff {T : FrobeniusCycle W R N} {k n r : ℕ} {θ : ℝ} :
    T.IsLargeDegree k n r θ ↔
      0 < r ∧ 2 * r ≤ k ∧ 0 < θ ∧ θ ≤ 1 ∧ n ^ 4 ≤ T.q ∧
        ((N : ℝ) * k * log T.q / θ) ^ 5 * (T.P : ℝ) ^ (3 * r) ≤ n := by
  constructor <;> rintro ⟨hr, hk, hθ, hθ₁, hn, hlow⟩ <;> exact ⟨hr, hk, hθ, hθ₁, hn, hlow⟩

/-- The large-degree condition is unchanged by postcomposing the letter maps with any ring
homomorphism. -/
@[simp] theorem isLargeDegree_map_iff (T : FrobeniusCycle W R N) {S : Type*} [CommRing S]
    (f : R →+* S) {k n r : ℕ} {θ : ℝ} : (T.map f).IsLargeDegree k n r θ ↔
      T.IsLargeDegree k n r θ := by
  constructor <;> rintro ⟨hr, hk, hθ, hθ₁, hn, hlow⟩ <;>
    exact ⟨hr, hk, hθ, hθ₁, by simpa only [map_q] using hn,
      by simpa only [map_q, map_P] using hlow⟩

/-- There are at least two variables per letter at large degree. -/
theorem IsLargeDegree.two_le_numVariables {T : FrobeniusCycle W R N} {k n r : ℕ} {θ : ℝ}
    (h : T.IsLargeDegree k n r θ) : 2 ≤ k := by
  have := h.rank_pos
  have := h.two_mul_rank_le
  omega

private theorem three_div_two_le_log_P (T : FrobeniusCycle W R N) : 3 / 2 ≤ log (T.P : ℝ) := by
  have h := log_le_log (by norm_num : 0 < (5 : ℝ)) (Nat.cast_le.mpr T.five_le_P)
  linarith [log_five_gt_d9]

/-- The logarithm of the residue size is at least the number of letters. -/
theorem numLetters_le_log_q (T : FrobeniusCycle W R N) : (N : ℝ) ≤ log T.q := by
  rw [q_def, Nat.cast_pow, log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [T.three_div_two_le_log_P])

private theorem IsLargeDegree.log_scale_le_degree {T : FrobeniusCycle W R N} {k n r : ℕ}
    {θ : ℝ} (h : T.IsLargeDegree k n r θ) : ((N : ℝ) * k * log T.q) ^ 5 ≤ n := by
  have hlog : 0 ≤ log T.q := (Nat.cast_nonneg N).trans T.numLetters_le_log_q
  have hA : 0 ≤ (N : ℝ) * k * log T.q := mul_nonneg (by positivity) hlog
  have hP : (1 : ℝ) ≤ T.P := by exact_mod_cast T.P_pos
  calc
    _ ≤ ((N : ℝ) * k * log T.q / θ) ^ 5 := by
      gcongr
      exact le_div_self hA h.tolerance_pos h.tolerance_le_one
    _ ≤ _ := (le_mul_of_one_le_right (pow_nonneg (div_nonneg hA h.tolerance_pos.le) _)
      (one_le_pow₀ hP)).trans h.le_degree

/-- At large degree the degree in each letter is positive. -/
theorem IsLargeDegree.degree_pos {T : FrobeniusCycle W R N} {k n r : ℕ} {θ : ℝ}
    (h : T.IsLargeDegree k n r θ) : 0 < n := by
  have hlog : 0 < log T.q := log_pos (by exact_mod_cast T.one_lt_q)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero T.neZero.ne)
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt h.two_le_numVariables)
  exact Nat.cast_pos.mp ((pow_pos (mul_pos (mul_pos hN hk) hlog) 5).trans_le h.log_scale_le_degree)

/-- The substitution degree and auxiliary degrees `n + k` fit within the half-cycle
Frobenius power under the interpolation ceiling and logarithmic lower bound. -/
theorem mul_degree_add_lt_P_pow (T : FrobeniusCycle W R N) {k n : ℕ} (hceil : n ^ 4 ≤ T.q)
    (hlow : ((N : ℝ) * k * log T.q) ^ 5 ≤ n) :
    N * k * (N / 2 + 2) * n + n + k < T.P ^ (N / 2) := by
  have hN₂ := T.two_le_numLetters
  have hhalf_mul : N / 2 * 2 = N :=
    (Nat.mul_comm _ _).trans (Nat.two_mul_div_two_of_even T.even)
  have hq : (T.P ^ (N / 2)) ^ 2 = T.q := by rw [← pow_mul, hhalf_mul, T.q_def]
  have hpow : n ^ 2 ≤ T.P ^ (N / 2) := by
    apply (pow_le_pow_iff_left₀ (n := 2) (Nat.zero_le _) (Nat.zero_le _) (by decide)).mp
    rw [← pow_mul, hq]
    exact hceil
  by_cases hk : k = 0
  · simp only [hk, mul_zero, zero_mul, zero_add, add_zero]
    by_cases hn : 1 < n
    · have hnsq : n < n ^ 2 := by
        simpa only [sq, one_mul] using Nat.mul_lt_mul_of_pos_right hn (Nat.zero_lt_of_lt hn)
      exact hnsq.trans_le hpow
    · have hP : 1 < T.P := (by decide : 1 < 5).trans_le T.five_le_P
      exact (Nat.le_of_not_gt hn).trans_lt (one_lt_pow₀ hP (by omega))
  have hNpow : 4 ≤ N ^ 2 := Nat.pow_le_pow_left hN₂ 2
  have hNk : 4 ≤ N ^ 2 * k := hNpow.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk))
  have hS : (N : ℝ) ^ 2 * k ≤ (N : ℝ) * k * log T.q := by
    calc
      _ = (N : ℝ) * k * N := by ring
      _ ≤ _ := by gcongr; exact T.numLetters_le_log_q
  have hn : 4 * N ^ 2 * k ≤ n := by
    have hA : 4 ≤ (N : ℝ) ^ 2 * k := by exact_mod_cast hNk
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    calc
      4 * (N : ℝ) ^ 2 * k ≤ ((N : ℝ) ^ 2 * k) ^ 2 := by nlinarith only [hA]
      _ ≤ ((N : ℝ) ^ 2 * k) ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ ((N : ℝ) * k * log T.q) ^ 5 := by gcongr
      _ ≤ _ := hlow
  have hfactor : N * k * (N / 2 + 2) + 1 + k < n := by
    have hhalf : N / 2 + 2 ≤ 2 * N := by omega
    have hmul := Nat.mul_le_mul_left (N * k) hhalf
    have hNpow₁ : 1 ≤ N ^ 2 := (by decide : 1 ≤ 4).trans hNpow
    nlinarith only [hmul, hn, hNk, Nat.mul_le_mul_right k hNpow₁]
  have hn₀ : 0 < n := by nlinarith only [hn, hNk]
  calc
    _ ≤ (N * k * (N / 2 + 2) + 1 + k) * n := by
      nlinarith only [Nat.le_mul_of_pos_right k hn₀]
    _ < n ^ 2 := by simpa only [sq] using Nat.mul_lt_mul_of_pos_right hfactor hn₀
    _ ≤ _ := hpow

/-- At large degree the substitution and auxiliary degrees fit in the half-cycle power. -/
theorem IsLargeDegree.mul_degree_add_lt_P_pow {T : FrobeniusCycle W R N} {k n r : ℕ} {θ : ℝ}
    (h : T.IsLargeDegree k n r θ) : N * k * (N / 2 + 2) * n + n + k < T.P ^ (N / 2) :=
  T.mul_degree_add_lt_P_pow h.degree_pow_le h.log_scale_le_degree

/-- The logarithm of the residue size is at least the step exponent. -/
theorem e_le_log_q (T : FrobeniusCycle W R N) : (T.e : ℝ) ≤ log T.q := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast T.two_le_numLetters
  have hp := log_le_log (by norm_num : 0 < (2 : ℝ)) (Nat.cast_le.mpr T.prime.two_le)
  have hp' : (1 / 2 : ℝ) ≤ log (T.p : ℝ) := by linarith [log_two_gt_d9]
  rw [q_def, P_def, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  calc
    (T.e : ℝ) = 2 * T.e * (1 / 2) := by ring
    _ ≤ (N : ℝ) * T.e * log T.p := by gcongr
    _ = _ := mul_assoc _ _ _

/-- The threshold `t = 3 * k * c` tested against the edge dimension budget, where the edge
congruence precision is `c = 5 * N * (k² * e * N)`. The defect condition on the forms uses
the scaled cutoff `3 * t`. -/
def edgeDefectThreshold (T : FrobeniusCycle W R N) (k : ℕ) : ℕ :=
  3 * k * (5 * N * (k ^ 2 * T.e * N))

/-- The edge threshold is `3 * k` times the edge precision. -/
theorem edgeDefectThreshold_def (T : FrobeniusCycle W R N) (k : ℕ) :
    T.edgeDefectThreshold k = 3 * k * (5 * N * (k ^ 2 * T.e * N)) := (rfl)

/-- Changing the target ring leaves the edge threshold unchanged. -/
@[simp] theorem map_edgeDefectThreshold (T : FrobeniusCycle W R N) {S : Type*} [CommRing S]
    (f : R →+* S) (k : ℕ) : (T.map f).edgeDefectThreshold k = T.edgeDefectThreshold k := by
  simp only [edgeDefectThreshold_def, map_e]

/-- The natural dimension-counting parameter meets the lower bound required at an edge. -/
theorem two_mul_succ_le_edgeDefectThreshold (T : FrobeniusCycle W R N) {k : ℕ} (hk : 0 < k) :
    2 * (k + 1) ≤ T.edgeDefectThreshold k := by
  have he : 0 < T.e := Nat.pos_of_ne_zero T.e_ne_zero
  have hN := T.two_le_numLetters
  have hprec : 2 ≤ 5 * N * (k ^ 2 * T.e * N) := by
    calc
      2 ≤ 5 * N := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ 3 * k * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hprec

/-- The logarithmic lower bound on the degree supplies the upper budget for the natural
edge parameter in the dimension-counting inequality. -/
theorem mul_edgeDefectThreshold_le_mul_degree (T : FrobeniusCycle W R N) {k n r : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hlow : ((N : ℝ) * k * log T.q / θ) ^ 5 * (T.P : ℝ) ^ (3 * r) ≤ n) :
    (8 : ℝ) * N * k * (T.edgeDefectThreshold k : ℝ) * (T.P : ℝ) ^ (2 * r) ≤ θ * n := by
  by_cases hk : k = 0
  · simpa only [hk, Nat.cast_zero, mul_zero, zero_mul] using mul_nonneg hθ.le (Nat.cast_nonneg n)
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast T.two_le_numLetters
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have he := T.e_le_log_q
  have hL : 3 ≤ log T.q := by
    rw [T.q_def, Nat.cast_pow, log_pow]
    calc
      3 = 2 * (3 / 2 : ℝ) := by norm_num
      _ ≤ _ := by gcongr; exact T.three_div_two_le_log_P
  let A : ℝ := N * k * log T.q
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hP : (1 : ℝ) ≤ T.P := by exact_mod_cast T.P_pos
  have hcoeff : 120 ≤ (N : ℝ) ^ 2 * k * 3 ^ 4 := by
    calc
      120 ≤ (2 : ℝ) ^ 2 * 1 * 3 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have hlogpow : 3 ^ 4 * (T.e : ℝ) ≤ log T.q ^ 5 := by
    calc
      _ ≤ log T.q ^ 4 * log T.q := by gcongr
      _ = _ := (pow_succ _ _).symm
  have hfactor : 0 ≤ (N : ℝ) ^ 3 * k ^ 4 * T.e := by positivity
  have hpoly : 120 * (N : ℝ) ^ 3 * k ^ 4 * T.e ≤ A ^ 5 := by
    calc
      _ ≤ ((N : ℝ) ^ 2 * k * 3 ^ 4) * ((N : ℝ) ^ 3 * k ^ 4 * T.e) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hfactor
      _ = (N : ℝ) ^ 5 * k ^ 5 * (3 ^ 4 * T.e) := by ring
      _ ≤ (N : ℝ) ^ 5 * k ^ 5 * log T.q ^ 5 := by gcongr
      _ = _ := by dsimp only [A]; ring
  have hdiv : A ≤ A / θ := le_div_self hA hθ hθ₁
  have hscale : A ^ 5 ≤ θ * (A / θ) ^ 5 := by
    calc
      _ = A * A ^ 4 := by ring
      _ ≤ A * (A / θ) ^ 4 := by gcongr
      _ = _ := by field_simp
  calc
    _ = (120 * (N : ℝ) ^ 3 * k ^ 4 * T.e) * (T.P : ℝ) ^ (2 * r) := by
      rw [T.edgeDefectThreshold_def]
      push_cast
      ring
    _ ≤ A ^ 5 * (T.P : ℝ) ^ (3 * r) := by gcongr; omega
    _ ≤ θ * (((N : ℝ) * k * log T.q / θ) ^ 5 * (T.P : ℝ) ^ (3 * r)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hscale (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hθ.le

/-- At large degree the natural edge parameter meets the lower dimension-counting bound. -/
theorem IsLargeDegree.two_mul_succ_le_edgeDefectThreshold {T : FrobeniusCycle W R N}
    {k n r : ℕ} {θ : ℝ} (h : T.IsLargeDegree k n r θ) :
    2 * (k + 1) ≤ T.edgeDefectThreshold k :=
  T.two_mul_succ_le_edgeDefectThreshold (Nat.zero_lt_of_lt h.two_le_numVariables)

/-- At large degree the natural edge parameter fits within the relative dimension budget. -/
theorem IsLargeDegree.mul_edgeDefectThreshold_le_mul_degree {T : FrobeniusCycle W R N}
    {k n r : ℕ} {θ : ℝ} (h : T.IsLargeDegree k n r θ) :
    (8 : ℝ) * N * k * (T.edgeDefectThreshold k : ℝ) * (T.P : ℝ) ^ (2 * r) ≤ θ * n :=
  T.mul_edgeDefectThreshold_le_mul_degree h.tolerance_pos h.tolerance_le_one h.le_degree

end TauCeti.FrobeniusCycle
