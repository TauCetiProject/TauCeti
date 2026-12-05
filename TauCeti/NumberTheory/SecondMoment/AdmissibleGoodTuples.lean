/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.SecondMoment.GoodTuple
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The weight of good tuples at the auxiliary levels

The complementary weight has two contributions: the loss from excluding individual labels
and the loss from requiring at least one primitive label. The separation of the cutoffs
makes the first small compared with `b⁻⁸`; the ratio of the number of places to the square of
the target rank gives the exponential saving in the second. The same argument applies to
each auxiliary level. The weight is the lower bound per tuple used in the identity coefficient
of the good-label projector in the Poincaré second moment.

The normalization follows `New.Data.re_coeff_one_sub_goodIdempotentAbove_le` in
[lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean
-/

public section

open Real Polynomial
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

private theorem sixty_four_le_log_b (D : AdmissibleData P vacuumBound x) :
    64 ≤ log (D.b : ℝ) :=
  (le_max_left _ _).trans ((P.max_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.constant_le))

private theorem sixty_four_le_cutoff (D : AdmissibleData P vacuumBound x) : (64 : ℝ) ≤ x := calc
  _ ≤ log (D.b : ℝ) := D.sixty_four_le_log_b
  _ ≤ log (D.b : ℝ) ^ 100 := by
    have h : 1 ≤ log (D.b : ℝ) := by linarith only [D.sixty_four_le_log_b]
    simpa only [pow_one] using pow_le_pow_right₀ h (by decide : 1 ≤ 100)
  _ ≤ _ := D.log_b_pow_le

-- Squaring the progression modulus lets us bound products with the place count.
private theorem q₂_sq_le_b (D : AdmissibleData P vacuumBound x) : P.q₂ (22 * D.e) ^ 2 ≤ D.b := by
  set L := log (D.b : ℝ)
  have hL : 64 ≤ L := D.sixty_four_le_log_b
  have hL₀ : 0 ≤ L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hx : 0 < (x : ℝ) := Nat.cast_pos.mpr D.x_pos
  have hxlog : 1 ≤ log (x : ℝ) := (le_log_iff_exp_le hx).2
    ((exp_one_lt_three.le.trans (by norm_num : (3 : ℝ) ≤ 64)).trans D.sixty_four_le_cutoff)
  have hx₁ : log (D.x₁ : ℝ) ≤ √L := by
    refine (le_sqrt (log_natCast_nonneg _) hL₀).2 ?_
    by_cases h : log (D.x₁ : ℝ) ≤ 1
    · exact (pow_le_pow_left₀ (log_natCast_nonneg _) h 2).trans (by simpa using hL₁)
    · exact (pow_le_pow_right₀ (le_of_not_ge h) (by decide : 2 ≤ 6)).trans D.log_x₁_pow_le
  have hscale : (10 ^ 6 : ℝ) * log (x : ℝ) ≤ √L := calc
    _ = log ((x : ℝ) ^ (10 ^ 6 : ℕ)) := by rw [log_pow]; norm_num
    _ ≤ log (D.x₁ : ℝ) := log_le_log (pow_pos hx _) (by exact_mod_cast D.pow_x_le_x₁)
    _ ≤ _ := hx₁
  have hC := (P.max_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.constant_le)
  have hd := (le_max_left (P.d : ℝ) (P.q₀ : ℝ)).trans ((le_max_right _ _).trans hC)
  have hq := (le_max_right (P.d : ℝ) (P.q₀ : ℝ)).trans ((le_max_right _ _).trans hC)
  have hlogL : log L ≤ 2 * √L := by
    calc
      log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2) := log_le_rpow_div hL₀ (by norm_num)
      _ = 2 * √L := by rw [sqrt_eq_rpow]; ring
  have hbase : log ((P.q₀ : ℝ) * P.d) ≤ 4 * √L := by
    rw [log_mul (by exact_mod_cast P.q₀_ne_zero) (by exact_mod_cast P.prime_d.ne_zero)]
    linarith only [log_le_log (by exact_mod_cast P.q₀_pos) hq,
      log_le_log (by exact_mod_cast P.prime_d.pos) hd, hlogL]
  have hs : ((22 * D.e : ℕ) : ℝ) + 6 ≤ (38 / 10 ^ 6) * √L := by
    linarith only [D.exponent_le, hxlog, hscale]
  have hq₂ : (0 : ℝ) < (P.q₂ (22 * D.e) : ℝ) := by
    rw [P.q₂_def]
    exact_mod_cast (pow_pos (Nat.mul_pos P.q₀_pos P.prime_d.pos) (22 * D.e + 6))
  have hlog : log ((P.q₂ (22 * D.e) : ℝ) ^ 2) ≤ L := calc
    _ = 2 * (((22 * D.e : ℕ) : ℝ) + 6) * log ((P.q₀ : ℝ) * P.d) := by
      rw [log_pow, P.q₂_def, Nat.cast_pow, log_pow]
      push_cast
      ring
    _ ≤ 2 * ((38 / 10 ^ 6) * √L) * (4 * √L) := by
      have hqd : (1 : ℝ) ≤ (P.q₀ : ℝ) * P.d := by
        exact_mod_cast Nat.mul_pos P.q₀_pos P.prime_d.pos
      have := log_nonneg hqd
      gcongr
    _ ≤ L := by nlinarith only [sq_sqrt hL₀, hL₀]
  exact_mod_cast (log_le_log_iff (pow_pos hq₂ 2) (Nat.cast_pos.mpr D.b_pos)).mp hlog

private theorem pow_eleven_le_totient_q₁ (D : AdmissibleData P vacuumBound x) :
    (x : ℝ) ^ 11 ≤ (P.q₁ (22 * D.e)).totient := calc
  _ = (√(x : ℝ)) ^ 22 := by rw [show (22 : ℕ) = 2 * 11 by decide, pow_mul, sq_sqrt (by positivity)]
  _ ≤ ((2 : ℝ) ^ D.e) ^ 22 := by gcongr; exact D.length_mem.1
  _ = (2 : ℝ) ^ (22 * D.e) := by rw [← pow_mul, mul_comm D.e]
  _ ≤ towerDeg (22 * D.e) := by exact_mod_cast two_pow_le_towerDeg (22 * D.e)
  _ ≤ _ := by
    have h : towerDeg (22 * D.e) ≤ (P.q₁ (22 * D.e)).totient := by
      rw [P.totient_q₁]
      exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.2 P.q₀_pos)
    exact_mod_cast h

private theorem goodTuple_primitive_budget (D : AdmissibleData P vacuumBound x) {q : ℕ}
    (hq : q ≤ D.b ^ 11) :
    let r := (3 : ℕ) ^ D.e'
    2 * (r : ℝ) * (2 * r * log (q : ℝ) + 1) * (9 * log (D.b : ℝ)) ≤
      ((P.q₁ (22 * D.e)).totient : ℝ) := by
  intro r
  set L := log (D.b : ℝ)
  have hL : 64 ≤ L := D.sixty_four_le_log_b
  have hL₁ : 1 ≤ L := by linarith
  have hx₁ : 1 ≤ (x : ℝ) := by exact_mod_cast D.x_pos
  have hr : (r : ℝ) ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hqlog : log q ≤ 11 * L := by
    rcases eq_or_ne q 0 with rfl | hq₀
    · simp; linarith
    have h := log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq₀) (by
      exact_mod_cast hq : (q : ℝ) ≤ (D.b : ℝ) ^ 11)
    rwa [log_pow, Nat.cast_ofNat] at h
  have hone : 1 ≤ (x : ℝ) ^ 5 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx₁) hL₁
  have hLpow : 4000 * L ^ 2 ≤ (x : ℝ) := calc
    _ ≤ L ^ 2 * L ^ 2 := by gcongr; nlinarith only [sq_nonneg (L - 64), hL]
    _ = L ^ 4 := by ring
    _ ≤ L ^ 100 := pow_le_pow_right₀ hL₁ (by decide)
    _ ≤ _ := D.log_b_pow_le
  calc
    _ ≤ 2 * (3 * (x : ℝ) ^ 5) * (2 * (3 * (x : ℝ) ^ 5) * (11 * L) + (x : ℝ) ^ 5 * L) * (9 * L) := by
      have := log_natCast_nonneg q
      gcongr
    _ ≤ (x : ℝ) ^ 10 * (4000 * L ^ 2) := by
      ring_nf
      gcongr
      norm_num
    _ ≤ (x : ℝ) ^ 10 * x := by gcongr
    _ ≤ _ := (pow_succ (x : ℝ) 10).symm.le.trans D.pow_eleven_le_totient_q₁

private theorem goodTuple_rank_sq_le (D : AdmissibleData P vacuumBound x) :
    ((3 : ℕ) ^ D.e') ^ 2 ≤ D.b := by
  have hx : 9 ≤ x := by
    exact_mod_cast (by norm_num : (9 : ℝ) ≤ 64).trans D.sixty_four_le_cutoff
  calc
    _ ≤ (3 * x ^ 5) ^ 2 := Nat.pow_le_pow_left D.rank_mem.2 2
    _ = x ^ 10 * 9 := by ring
    _ ≤ x ^ 11 := Nat.mul_le_mul_left _ hx
    _ ≤ D.x₁ := (pow_le_pow_right₀ (by omega) (by decide : 11 ≤ 10 ^ 6)).trans D.pow_x_le_x₁
    _ ≤ D.b := (Nat.le_self_pow (by decide) _).trans D.pow_x₁_le_b

private theorem goodTuple_excluded_budget (D : AdmissibleData P vacuumBound x) {q : ℕ}
    (hq : D.b ^ 10 ≤ q) :
    let M := P.q₂ (22 * D.e)
    let r := (3 : ℕ) ^ D.e'
    let f := (P.q₁ (22 * D.e)).totient
    (f : ℝ) * ((1 + M + 2 * r) / q) + exp (-(9 * log (D.b : ℝ))) ≤
      ((D.b : ℝ) ^ 8)⁻¹ / 2 := by
  intro M r f
  have hM : (M : ℝ) ^ 2 ≤ (D.b : ℝ) := by exact_mod_cast D.q₂_sq_le_b
  have hr : (r : ℝ) ^ 2 ≤ (D.b : ℝ) := by exact_mod_cast D.goodTuple_rank_sq_le
  have hf_nat : f ≤ M := calc
    _ ≤ P.q₁ (22 * D.e) := Nat.totient_le _
    _ ≤ M := Nat.le_of_dvd (by
      dsimp only [M]
      rw [P.q₂_def]
      exact pow_pos (Nat.mul_pos P.q₀_pos P.prime_d.pos) _)
      ((dvd_mul_right _ P.d).trans (P.q₁_mul_d_dvd_q₂ _))
  have hf : (f : ℝ) ≤ M := by exact_mod_cast hf_nat
  have hb : (10 : ℝ) ≤ D.b := calc
    _ ≤ log (D.b : ℝ) := by linarith only [D.sixty_four_le_log_b]
    _ ≤ _ := log_le_self (Nat.cast_nonneg D.b)
  have hnum : (f : ℝ) * (1 + M + 2 * r) ≤ 4 * D.b := by
    have h₁ : (f : ℝ) ≤ D.b := by nlinarith only [hf, hM, sq_nonneg ((M : ℝ) - 1), hb]
    have h₂ : (f : ℝ) * M ≤ D.b := (mul_le_mul_of_nonneg_right hf (by positivity)).trans
      ((sq (M : ℝ)).symm.le.trans hM)
    have h₃ : (f : ℝ) * r ≤ D.b := by
      have := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg r)
      nlinarith only [this, hM, hr, sq_nonneg ((M : ℝ) - r)]
    nlinarith only [h₁, h₂, h₃]
  have hq' : (D.b : ℝ) ^ 10 ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := (by positivity : 0 < (D.b : ℝ) ^ 10).trans_le hq'
  have hexp : exp (-(9 * log (D.b : ℝ))) = ((D.b : ℝ) ^ 9)⁻¹ := by
    rw [exp_neg, ← Nat.cast_ofNat (R := ℝ) (n := 9), exp_natCast_mul, exp_log (by positivity)]
  calc
    _ ≤ (4 * D.b : ℝ) / q + ((D.b : ℝ) ^ 9)⁻¹ := by
      rw [hexp, ← mul_div_assoc]
      gcongr
    _ ≤ (4 * D.b : ℝ) / (D.b : ℝ) ^ 10 + ((D.b : ℝ) ^ 9)⁻¹ := by gcongr
    _ = (5 : ℝ) / (D.b : ℝ) ^ 9 := by rw [pow_succ]; field_simp; norm_num
    _ ≤ _ := by
      rw [pow_succ, ← one_div, div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (D.b : ℝ) ^ 8)]

/-- At either auxiliary level the good tuples carry all but `b⁻⁸ / 2` of the uniform
lower weight used for the Green label idempotents. The fields may be the residue fields
at the chosen places: each has `q` elements, and there is one place per cyclotomic label.
The root exclusion uses the actual modulus `q₂` of the datum. -/
theorem one_sub_ncard_isGoodTuple_mul_le_admissible (D : AdmissibleData P vacuumBound x)
    {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ w, Field (K w)] [∀ w, Finite (K w)]
    {q : ℕ} (hq : q ∈ Set.Icc (D.b ^ 10) (D.b ^ 11)) (hK : ∀ w, Nat.card (K w) = q)
    (hcard : Fintype.card ι = (P.q₁ (22 * D.e)).totient) :
    let r := (3 : ℕ) ^ D.e'
    1 - {c : ∀ w, (K w)[X] | (∀ w, (c w).natDegree = r) ∧
        SecondMoment.IsGoodTuple (P.q₂ (22 * D.e)) c}.ncard *
          ((1 - (r : ℝ) / q) / (q : ℝ) ^ r) ^ Fintype.card ι ≤ ((D.b : ℝ) ^ 8)⁻¹ / 2 := by
  intro r
  let M := P.q₂ (22 * D.e)
  let ε := (1 + (M : ℝ) + 2 * r) / q
  have hbudget : (Fintype.card ι : ℝ) * ε + exp (-(9 * log (D.b : ℝ))) ≤
      ((D.b : ℝ) ^ 8)⁻¹ / 2 := by rw [hcard]; exact D.goodTuple_excluded_budget hq.1
  have hε : ε ≤ 1 := by
    have hf : (1 : ℝ) ≤ Fintype.card ι := by
      rw [hcard]
      exact_mod_cast Nat.totient_pos.2 (P.q₁_pos _)
    have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    have hsmall : ((D.b : ℝ) ^ 8)⁻¹ / 2 ≤ 1 := by
      have := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 8) hb)
      linarith
    have hε₀ : 0 ≤ ε := by positivity
    have hm := mul_le_mul_of_nonneg_right hf hε₀
    linarith only [hm, hbudget, hsmall, (exp_pos (-(9 * log (D.b : ℝ)))).le]
  have hM : M ≠ 0 := by
    dsimp only [M]
    rw [P.q₂_def]
    exact (pow_pos (Nat.mul_pos P.q₀_pos P.prime_d.pos) _).ne'
  have hr : 0 < r := by dsimp only [r]; positivity
  have hprim := D.goodTuple_primitive_budget hq.2
  rw [← hcard] at hprim
  exact (SecondMoment.one_sub_ncard_isGoodTuple_mul_le hK hM hr le_rfl hε hprim).trans hbudget

end TauCeti.OneSidedBound.AdmissibleData
