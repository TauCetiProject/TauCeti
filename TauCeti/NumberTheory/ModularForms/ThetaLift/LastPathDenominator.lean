/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData

import TauCeti.Algebra.Module.Submodule.ChainDenominator
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# Denominators of periods along two theta-lift chains

A last-path period sums pairings of endpoints of two chains. A scalar clearing the
branching pairings and a common denominator for each edge yield a single denominator
for the whole sum, with no factor for the number of its terms. We bound this denominator
at the separated scales of the theta-lift construction.

The denominator and scale are those of `New.Data.liftDenominator` and
`New.Data.exists_mul_lastPathPeriod_mem_embValRing` in
`grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open scoped BigOperators NNReal

namespace TauCeti.ThetaLift

/-- If `d` clears each edge of both halves of a period sum, and `a` clears the pairing of
integral endpoints, then `a * d ^ (2 * m)` clears the whole period. The coefficients of the
sum must be integral, but the same denominator works for every finite sum. -/
theorem mul_sum_pairing_mem_of_chain {R : Type*} [CommSemiring R] {O : Subsemiring R} {m : ℕ}
    {V : Bool → Fin (m + 1) → Type*} [∀ z j, AddCommMonoid (V z j)]
    [∀ z j, Module R (V z j)] {I : Type*} (s : Finset I)
    (L : I → ∀ z j, Submodule O (V z j)) (v : I → ∀ z j, V z j)
    (A : I → ∀ z, ∀ j : Fin m, V z j.castSucc →ₗ[R] V z j.succ)
    (B : I → V false (Fin.last m) →ₗ[R] V true (Fin.last m) →ₗ[R] R)
    (c : I → R) (a d : R) (hc : ∀ i ∈ s, c i ∈ O)
    (h₀ : ∀ i ∈ s, ∀ z, v i z 0 ∈ L i z 0)
    (hv : ∀ i ∈ s, ∀ z j, v i z j.succ = A i z j (v i z j.castSucc))
    (hA : ∀ i ∈ s, ∀ z (j : Fin m) (w : V z j.castSucc),
      w ∈ L i z j.castSucc → d • A i z j w ∈ L i z j.succ)
    (hB : ∀ i ∈ s, ∀ u ∈ L i false (Fin.last m), ∀ w ∈ L i true (Fin.last m), a * B i u w ∈ O) :
    (a * d ^ (2 * m)) * (∑ i ∈ s, c i * B i (v i false (Fin.last m)) (v i true (Fin.last m))) ∈
      O := by
  rw [Finset.mul_sum]
  refine O.sum_mem fun i hi ↦ ?_
  have hend (z : Bool) : d ^ m • v i z (Fin.last m) ∈ L i z (Fin.last m) :=
    Submodule.pow_smul_mem_of_chain (L i z) (v i z) (A i z) d (h₀ i hi z) (hv i hi z)
      (hA i hi z) (Fin.last m)
  have h := O.mul_mem (hc i hi) (hB i hi _ (hend false) _ (hend true))
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  convert h using 1
  rw [two_mul, pow_add]
  ring

end TauCeti.ThetaLift

namespace TauCeti.OneSidedBound.AdmissibleData

open Real

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- A common denominator candidate for a single last-path edge. Here `f` is the number
of infinite places and `2 * n` bounds the ranks at the nodes. The two factors budget the
change to standard data and the boxes of the weight diagram, respectively. -/
def lastPathEdgeDenominator (D : AdmissibleData P vacuumBound x) (f n : ℕ) : ℕ :=
  ((D.p₀ * D.p₁) ^ D.b) ^ (2 * f * (2 * n) ^ 2) *
    ((D.p₀ * D.p₁) ^ D.b * P.d) ^ (D.b * ((3 : ℕ) ^ D.e') ^ 4)

/-- The single-edge denominator is the product of its standard-data and box factors. -/
theorem lastPathEdgeDenominator_def (D : AdmissibleData P vacuumBound x) (f n : ℕ) :
    D.lastPathEdgeDenominator f n =
      ((D.p₀ * D.p₁) ^ D.b) ^ (2 * f * (2 * n) ^ 2) *
        ((D.p₀ * D.p₁) ^ D.b * P.d) ^ (D.b * ((3 : ℕ) ^ D.e') ^ 4) := (rfl)

/-- The common edge denominator is divisible by the product for an edge whose matrix size
(number of entries) and box count are within the uniform budgets. -/
theorem dvd_lastPathEdgeDenominator (D : AdmissibleData P vacuumBound x) {f n entries boxes : ℕ}
    (hentries : entries ≤ (2 * n) ^ 2) (hboxes : boxes ≤ D.b * ((3 : ℕ) ^ D.e') ^ 4) :
    ((D.p₀ * D.p₁) ^ D.b) ^ (2 * f * entries) *
      ((D.p₀ * D.p₁) ^ D.b * P.d) ^ boxes ∣ D.lastPathEdgeDenominator f n := by
  rw [D.lastPathEdgeDenominator_def]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ (Nat.mul_le_mul_left _ hentries)) (pow_dvd_pow _ hboxes)

/-- The edge denominator is positive, including when one of its exponents vanishes. -/
theorem lastPathEdgeDenominator_pos (D : AdmissibleData P vacuumBound x) (f n : ℕ) :
    0 < D.lastPathEdgeDenominator f n := by
  rw [D.lastPathEdgeDenominator_def]
  have hM := Nat.mul_pos D.prime_p₀.pos D.prime_p₁.pos
  have hpow := pow_pos hM D.b
  exact Nat.mul_pos (pow_pos hpow _) (pow_pos (Nat.mul_pos hpow P.prime_d.pos) _)

/-- A logarithmic estimate for the edge denominator in terms of the cutoff and the large
scale, using the coarse bounds on the number of places and the grid rank. -/
theorem log_lastPathEdgeDenominator_le (D : AdmissibleData P vacuumBound x) {f n : ℕ}
    (hf : f ≤ x ^ 12) (hn : n ≤ x ^ 7) :
    log (D.lastPathEdgeDenominator f n : ℝ) ≤ (x : ℝ) ^ 31 * (D.b : ℝ) ^ 2 := by
  have hlog : log (D.b : ℝ) ≤ x :=
    (le_self_pow₀ (by linarith [D.sixty_four_le_log_b]) (by decide : 100 ≠ 0)).trans D.log_b_pow_le
  have hx : (64 : ℝ) ≤ x := D.sixty_four_le_log_b.trans hlog
  have hb : 1 ≤ (D.b : ℝ) := by exact_mod_cast D.b_pos
  have hd : log (P.d : ℝ) ≤ x := (log_le_self (Nat.cast_nonneg _)).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((P.max_le_constantBound vacuumBound).trans
        ((P.constantBound_le_log vacuumBound D.constant_le).trans hlog))))
  have hp₀ : (D.p₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.prime_p₀.ne_zero
  have hp₁ : (D.p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.prime_p₁.ne_zero
  have hM : log ((D.p₀ : ℝ) * D.p₁) ≤ 22 * x := by
    have h (p : ℕ) (hp : p.Prime) (hle : p ≤ D.b ^ 11) : log (p : ℝ) ≤ 11 * log D.b := by
      simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using
        log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hle)
    rw [log_mul hp₀ hp₁]
    linarith [h D.p₀ D.prime_p₀ D.p₀_mem.2, h D.p₁ D.prime_p₁ D.p₁_mem.2]
  have hbase := pow_ne_zero D.b (mul_ne_zero hp₀ hp₁)
  have hd₀ : (P.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.prime_d.ne_zero
  simp only [D.lastPathEdgeDenominator_def, Nat.cast_mul, Nat.cast_pow,
    log_mul (pow_ne_zero _ hbase) (pow_ne_zero _ (mul_ne_zero hbase hd₀)),
    log_pow, log_mul hbase hd₀]
  push_cast
  have hr : (3 : ℝ) ^ D.e' ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hf' : (f : ℝ) ≤ (x : ℝ) ^ 12 := by exact_mod_cast hf
  have hn' : (n : ℝ) ≤ (x : ℝ) ^ 7 := by exact_mod_cast hn
  have hsum : (D.b : ℝ) * (22 * (x : ℝ)) + x ≤ 23 * (x : ℝ) * D.b := by
    nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg x)]
  -- Estimate the standard-data and box contributions separately.
  calc
    _ ≤ (2 * (x : ℝ) ^ 12 * (2 * (x : ℝ) ^ 7) ^ 2) * ((D.b : ℝ) * (22 * x)) +
        ((D.b : ℝ) * (3 * (x : ℝ) ^ 5) ^ 4) * (23 * (x : ℝ) * D.b) := by
      have hMnonneg : 0 ≤ log ((D.p₀ : ℝ) * D.p₁) := by
        rw [← Nat.cast_mul]; exact log_natCast_nonneg _
      have hfirst := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg D.b)
      exact add_le_add
        (mul_le_mul (by gcongr) hfirst (by positivity) (by positivity))
        (mul_le_mul (by gcongr) ((add_le_add hfirst hd).trans hsum)
          (by positivity) (by positivity))
    _ = 176 * (x : ℝ) ^ 27 * D.b + 1863 * (x : ℝ) ^ 21 * (D.b : ℝ) ^ 2 := by ring
    _ ≤ 2039 * (x : ℝ) ^ 27 * (D.b : ℝ) ^ 2 := by
      have hxb := pow_le_pow_right₀ (by linarith : 1 ≤ (x : ℝ)) (by decide : 21 ≤ 27)
      have hb₂ := le_self_pow₀ hb (by decide : 2 ≠ 0)
      nlinarith only [mul_le_mul_of_nonneg_left hb₂ (by positivity : 0 ≤ (x : ℝ) ^ 27),
        mul_le_mul_of_nonneg_right hxb (by positivity : 0 ≤ (D.b : ℝ) ^ 2)]
    _ ≤ _ := by
      rw [show (31 : ℕ) = 4 + 27 by decide, pow_add]
      gcongr
      exact (by norm_num : (2039 : ℝ) ≤ 64 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hx _)

/-- At admissible cutoffs, the edge denominators for both halves and a branching-pairing
factor of log size at most `x^98 b²` fit in `exp (x^99 b²)`. -/
theorem lastPath_period_denominator_le (D : AdmissibleData P vacuumBound x) {f n a : ℕ}
    (hf : f ≤ x ^ 12) (hn : n ≤ x ^ 7) (ha : log (a : ℝ) ≤ (x : ℝ) ^ 98 * (D.b : ℝ) ^ 2) :
    ((a * D.lastPathEdgeDenominator f n ^ (2 * (2 ^ D.e)) : ℕ) : ℝ) ≤
      exp ((x : ℝ) ^ 99 * (D.b : ℝ) ^ 2) := by
  have hlog : log (D.b : ℝ) ≤ x :=
    (le_self_pow₀ (by linarith [D.sixty_four_le_log_b]) (by decide : 100 ≠ 0)).trans D.log_b_pow_le
  have hx : (64 : ℝ) ≤ x := D.sixty_four_le_log_b.trans hlog
  have hraw := D.log_lastPathEdgeDenominator_le hf hn
  have hm : (2 : ℝ) ^ D.e ≤ x := by exact_mod_cast D.chainLength_le_cutoff
  by_cases ha₀ : a = 0
  · simp [ha₀, (exp_pos _).le]
  apply le_exp_of_log_le
  have hden : (D.lastPathEdgeDenominator f n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (D.lastPathEdgeDenominator_pos f n).ne'
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (Nat.cast_ne_zero.mpr ha₀) (pow_ne_zero _ hden),
    log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (x : ℝ) ^ 98 * (D.b : ℝ) ^ 2 + (2 * x) * ((x : ℝ) ^ 31 * (D.b : ℝ) ^ 2) :=
      add_le_add ha (mul_le_mul (by gcongr) hraw (log_natCast_nonneg _) (by positivity))
    _ ≤ (x : ℝ) ^ 99 * (D.b : ℝ) ^ 2 := by
      have hh := pow_le_pow_right₀ (by linarith : 1 ≤ (x : ℝ)) (by decide : 32 ≤ 98)
      have hb₀ : 0 ≤ (D.b : ℝ) ^ 2 := by positivity
      rw [pow_succ _ 98]
      nlinarith only [mul_le_mul_of_nonneg_right hh hb₀,
        mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ x by linarith)
          (show 0 ≤ (x : ℝ) ^ 98 * (D.b : ℝ) ^ 2 by positivity)]

end TauCeti.OneSidedBound.AdmissibleData
