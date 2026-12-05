/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.SecondMoment.GoodTuple
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# Good label weights at the auxiliary primes of a theta-lift chain

At either auxiliary prime, good tuples of labels have total weight at least `1 - 1/(2b⁸)`.
The large cutoff separates the size of a residue field from the rank and the modulus of the
excluded roots; the lower bound on the number of places makes tuples without a primitive label
rare. This weight estimate is the counting input for the good-form projection in the
second-moment bound for Poincaré series.

The application of the good tuple count at these scales is the arithmetic step of
`New.Data.bad_types_rare` in lsernau/grh-lean (`72fead1`,
`grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean`).
-/

public section

open NumberField Real Set
open scoped NNReal Polynomial

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

private theorem sixty_four_le_cutoff (D : AdmissibleData P vacuumBound x) : (64 : ℝ) ≤ x :=
  D.sixty_four_le_log_b.trans
    ((le_self_pow₀ (by linarith [D.sixty_four_le_log_b]) (by decide : 100 ≠ 0)).trans
      D.log_b_pow_le)

/-- The modulus controlling the excluded roots at the auxiliary primes does not exceed the
large cutoff. -/
theorem q₂_le_large_cutoff : P.q₂ (22 * D.e) ≤ D.b := by
  have hx : 0 < (x : ℝ) := Nat.cast_pos.mpr D.x_pos
  have hb : 0 < (D.b : ℝ) := Nat.cast_pos.mpr D.b_pos
  have hL : 0 < log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  have hlogx : 1 ≤ log (x : ℝ) := (le_log_iff_exp_le hx).mpr
    (exp_one_lt_three.le.trans ((by norm_num : (3 : ℝ) ≤ 64).trans D.sixty_four_le_cutoff))
  have hlogx₁ : log (x : ℝ) ≤ log (D.x₁ : ℝ) :=
    log_le_log hx (Nat.cast_le.mpr ((Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁))
  have hparams := (P.max_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.constant_le)
  have hq := log_le_log (Nat.cast_pos.mpr P.q₀_pos)
    ((le_max_right _ _).trans ((le_max_right _ _).trans hparams) : (P.q₀ : ℝ) ≤ log D.b)
  have hd := log_le_log (Nat.cast_pos.mpr P.prime_d.pos)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hparams) : (P.d : ℝ) ≤ log D.b)
  have hlog := log_le_log (pow_pos hL 100) D.log_b_pow_le
  norm_num only [log_pow, Nat.cast_ofNat] at hlog
  rw [← Nat.cast_le (α := ℝ), P.q₂_def, Nat.cast_pow, Nat.cast_mul]
  have hqd := mul_pos (Nat.cast_pos (α := ℝ).mpr P.q₀_pos) (Nat.cast_pos.mpr P.prime_d.pos)
  apply (log_le_log_iff (pow_pos hqd _) hb).mp
  rw [log_pow, log_mul (Nat.cast_ne_zero.mpr P.q₀_ne_zero) (Nat.cast_ne_zero.mpr P.prime_d.ne_zero)]
  calc
    _ ≤ (38 * log (x : ℝ)) * (log (x : ℝ) / 50) := by
      gcongr
      · have hs := D.exponent_le
        push_cast at hs ⊢
        linarith only [hs, hlogx]
      · linarith only [hq, hd, hlog]
    _ ≤ log (x : ℝ) ^ 2 := by nlinarith only [sq_nonneg (log (x : ℝ))]
    _ ≤ log (D.x₁ : ℝ) ^ 6 := by
      exact (pow_le_pow_left₀ (by linarith) hlogx₁ 2).trans
        (pow_le_pow_right₀ (hlogx.trans hlogx₁) (by decide))
    _ ≤ log (D.b : ℝ) := D.log_x₁_pow_le

/-- The cyclotomic host has at least `x¹¹` infinite places. -/
theorem pow_eleven_le_host_place_count :
    x ^ 11 ≤ Fintype.card (InfinitePlace (P.hostField (22 * D.e))) := by
  have hm := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 22
  rw [pow_mul _ 2 11, sq_sqrt (Nat.cast_nonneg x), ← pow_mul'] at hm
  have hm' : x ^ 11 ≤ 2 ^ (22 * D.e) := by exact_mod_cast hm
  rw [Fintype.card_congr (P.hostPlaceEquiv _), ZMod.card_units_eq_totient, P.totient_q₁]
  exact hm'.trans ((two_pow_le_towerDeg _).trans
    (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr P.q₀_pos)))

private theorem host_place_count_mul_sixteen_le :
    16 * Fintype.card (InfinitePlace (P.hostField (22 * D.e))) ≤ D.b := by
  have hx : 16 ≤ x := by exact_mod_cast
    ((by norm_num : (16 : ℝ) ≤ 64).trans D.sixty_four_le_cutoff)
  have hx₁ := hx.trans ((Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁)
  rw [Fintype.card_congr (P.hostPlaceEquiv _), ZMod.card_units_eq_totient]
  calc
    _ ≤ P.q₁ (22 * D.e) * D.x₁ := by
      rw [mul_comm 16]
      exact Nat.mul_le_mul (Nat.totient_le _) hx₁
    _ ≤ D.b := Nat.le_of_dvd D.b_pos D.order_mul_dvd_b

private theorem ternary_rank_le_large_cutoff : 3 ^ D.e' ≤ D.b := by
  have hx : 3 ≤ x := by exact_mod_cast
    ((by norm_num : (3 : ℝ) ≤ 64).trans D.sixty_four_le_cutoff)
  calc
    _ ≤ 3 * x ^ 5 := D.rank_mem.2
    _ ≤ x ^ 6 := by simpa only [pow_succ' x 5] using Nat.mul_le_mul_right (x ^ 5) hx
    _ ≤ D.x₁ := (pow_le_pow_right₀ D.x_pos (by decide : 6 ≤ 10 ^ 6)).trans D.pow_x_le_x₁
    _ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b

private theorem good_tuple_primitive_budget {p : ℕ} (hp : p ≤ D.b ^ 11) :
    let r : ℕ := 3 ^ D.e'
    2 * (r : ℝ) * (2 * r * log p + 1) * (9 * log (D.b : ℝ)) ≤
      Fintype.card (InfinitePlace (P.hostField (22 * D.e))) := by
  intro r
  have hb := D.sixty_four_le_log_b
  have hx : 1 ≤ (x : ℝ) := Nat.one_le_cast.mpr D.x_pos
  have hlogp : log (p : ℝ) ≤ 11 * log (D.b : ℝ) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp₀
    · simp only [Nat.cast_zero, log_zero]
      positivity
    have hp' : (p : ℝ) ≤ (D.b : ℝ) ^ 11 := by exact_mod_cast hp
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (Nat.cast_pos.mpr hp₀) hp'
  have hr : (r : ℝ) ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hunit : 1 ≤ (x : ℝ) ^ 5 * log (D.b : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) (by linarith)
  have hscale : 4000 * log (D.b : ℝ) ^ 2 ≤ x := calc
    _ ≤ log (D.b : ℝ) ^ 4 := by
      rw [pow_mul _ 2 2, sq (log (D.b : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_right
        ((by norm_num : (4000 : ℝ) ≤ 64 ^ 2).trans (by gcongr)) (sq_nonneg _)
    _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := D.log_b_pow_le
  calc
    _ ≤ 2 * (3 * (x : ℝ) ^ 5) * (2 * (3 * (x : ℝ) ^ 5) * (11 * log (D.b : ℝ)) +
        (x : ℝ) ^ 5 * log (D.b : ℝ)) * (9 * log (D.b : ℝ)) := by
      gcongr
    _ = (x : ℝ) ^ 10 * (3618 * log (D.b : ℝ) ^ 2) := by ring
    _ ≤ (x : ℝ) ^ 10 * x := by gcongr; linarith only [hscale, sq_nonneg (log (D.b : ℝ))]
    _ ≤ _ := by rw [← pow_succ]; exact_mod_cast D.pow_eleven_le_host_place_count

private theorem good_tuple_allowed_budget {p : ℕ} (hp : D.b ^ 10 ≤ p) :
    let f := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
    let r : ℕ := 3 ^ D.e'
    (f : ℝ) * ((1 + P.q₂ (22 * D.e) + 2 * r) / (p : ℝ)) ≤ 1 / (4 * (D.b : ℝ) ^ 8) := by
  intro f r
  have hb : 1 ≤ (D.b : ℝ) := Nat.one_le_cast.mpr D.b_pos
  have hp' : (D.b : ℝ) ^ 10 ≤ p := by exact_mod_cast hp
  have hf : 16 * (f : ℝ) ≤ D.b := by exact_mod_cast D.host_place_count_mul_sixteen_le
  have hq : (P.q₂ (22 * D.e) : ℝ) ≤ D.b := Nat.cast_le.mpr D.q₂_le_large_cutoff
  have hr : (r : ℝ) ≤ D.b := Nat.cast_le.mpr D.ternary_rank_le_large_cutoff
  calc
    _ ≤ (D.b / 16 : ℝ) * (4 * D.b / (D.b : ℝ) ^ 10) := by
      gcongr
      · linarith
      · linarith
    _ = _ := by field_simp; ring

/-- At either auxiliary prime, the good label tuples carry all but `1/(2b⁸)` of the total
normalized weight. The index type describes the chosen places above that prime, one for each
infinite place of the host; the fields are their residue fields. -/
theorem one_sub_good_tuple_weight_le {ι : Type*} [Fintype ι] (K : ι → Type*)
    [∀ w, Field (K w)] {p : ℕ}
    (hp : p ∈ Icc (D.b ^ 10) (D.b ^ 11)) (hK : ∀ w, Nat.card (K w) = p)
    (hι : Fintype.card ι = Fintype.card (InfinitePlace (P.hostField (22 * D.e)))) :
    let r : ℕ := 3 ^ D.e'
    1 - {c : ∀ w, (K w)[X] | (∀ w, (c w).natDegree = r) ∧
      SecondMoment.IsGoodTuple (P.q₂ (22 * D.e)) c}.ncard *
      ((1 - r / (p : ℝ)) / (p : ℝ) ^ r) ^ Fintype.card ι ≤ 1 / (2 * (D.b : ℝ) ^ 8) := by
  intro r
  let ε : ℝ := (1 + P.q₂ (22 * D.e) + 2 * r) / (p : ℝ)
  have hb : 4 ≤ (D.b : ℝ) := by linarith [D.sixty_four_le_log_b, log_le_self (Nat.cast_nonneg D.b)]
  have hallow : (Fintype.card ι : ℝ) * ε ≤ 1 / (4 * (D.b : ℝ) ^ 8) :=
    hι ▸ D.good_tuple_allowed_budget hp.1
  have hf : 1 ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr
    (hι.symm ▸ (one_le_pow₀ D.x_pos |>.trans D.pow_eleven_le_host_place_count))
  have hε : ε ≤ 1 := calc
    _ ≤ Fintype.card ι * ε := le_mul_of_one_le_left (by dsimp [ε]; positivity) hf
    _ ≤ _ := hallow
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by
      have h : (1 : ℝ) ≤ (D.b : ℝ) ^ 8 := one_le_pow₀ (by linarith)
      linarith)
  have hprim : exp (-(9 * log (D.b : ℝ))) ≤ 1 / (4 * (D.b : ℝ) ^ 8) := calc
    _ = 1 / (D.b : ℝ) ^ 9 := by
      have he := exp_natCast_mul 9 (log (D.b : ℝ))
      simpa only [Nat.cast_ofNat, exp_log (Nat.cast_pos.mpr D.b_pos), exp_neg, one_div] using
        congrArg Inv.inv he
    _ ≤ _ := by
      gcongr
      rw [pow_succ' _ 8]
      gcongr
  have hq : P.q₂ (22 * D.e) ≠ 0 := by
    rw [P.q₂_def]
    exact pow_ne_zero _ (Nat.mul_ne_zero P.q₀_ne_zero P.prime_d.ne_zero)
  have hp₀ : 0 < p := (pow_pos D.b_pos _).trans_le hp.1
  have (w : ι) : Finite (K w) := Nat.finite_of_card_ne_zero (hK w ▸ hp₀.ne')
  have h := SecondMoment.one_sub_ncard_isGoodTuple_mul_le (r := r) hK hq
    (pow_pos (by decide) _) (ε := ε) le_rfl hε
    (by rw [hι]; exact D.good_tuple_primitive_budget hp.2)
  exact h.trans ((add_le_add hallow hprim).trans_eq (by ring))

end TauCeti.OneSidedBound.AdmissibleData
