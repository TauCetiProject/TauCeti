/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.SecondMoment.GoodTuple
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Idempotent
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Ranks

/-!
# The identity coefficient of the good-label sum at admissible scales

For fields of size `p ∈ [b¹⁰, b¹¹]`, indexed by as many indices as the host has infinite places,
the good tuples of degree `3 ^ e'` for modulus `q₂` have summed Green identity coefficient with
real part at least `1 - 1/(2b⁸)` when the labels split in the chosen extensions. This is the loss
bound for the good-form projection in the Poincaré second moment when the fields and indices are
supplied by the places above an auxiliary prime.

The estimate follows `New.Data.re_coeff_one_sub_goodIdempotentAbove_le`, the coefficient bound
used in `New.Data.bad_types_rare`, in lsernau/grh-lean (`72fead1`,
`grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open NumberField Polynomial Real Set TauCeti.HallAlgebra TauCeti.SecondMoment
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

private theorem log_q₂_le_log_cutoff_sq : log (P.q₂ (22 * D.e) : ℝ) ≤ log (x : ℝ) ^ 2 := by
  have hL : 0 < log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  have hx := D.three_pow_eight_le_cutoff
  have hlogx : 1 ≤ log (x : ℝ) := (le_log_iff_exp_le (Nat.cast_pos.mpr D.x_pos)).mpr
    (exp_one_lt_three.le.trans (Nat.cast_le.mpr (by omega : (3 : ℕ) ≤ x)))
  have hparams := (P.max_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.constant_le)
  have hq : (P.q₀ : ℝ) ≤ log D.b := by grind
  have hd : (P.d : ℝ) ≤ log D.b := by grind
  have hlog := log_le_log (pow_pos hL 100) D.log_b_pow_le
  norm_num only [log_pow, Nat.cast_ofNat] at hlog
  have hqlog := log_le_log (Nat.cast_pos.mpr P.q₀_pos) hq
  have hdlog := log_le_log (Nat.cast_pos.mpr P.prime_d.pos) hd
  rw [P.q₂_def, Nat.cast_pow, Nat.cast_mul, log_pow,
    log_mul (Nat.cast_ne_zero.mpr P.q₀_ne_zero) (Nat.cast_ne_zero.mpr P.prime_d.ne_zero)]
  calc
    _ ≤ (38 * log (x : ℝ)) * (log (x : ℝ) / 50) := by
      gcongr
      · have hs := D.exponent_le
        push_cast at hs ⊢
        linarith only [hs, hlogx]
      · linarith only [hqlog, hdlog, hlog]
    _ ≤ log (x : ℝ) ^ 2 := by nlinarith only [sq_nonneg (log (x : ℝ))]

private theorem host_place_count_mul_sixteen_le :
    16 * Fintype.card (InfinitePlace (P.hostField (22 * D.e))) ≤ D.b := by
  have hx := D.three_pow_eight_le_cutoff
  have hx₁ : 16 ≤ D.x₁ := (by omega : 16 ≤ x).trans D.x_le_x₁_and_x₁_le_b.1
  rw [Fintype.card_congr (P.hostPlaceEquiv _), ZMod.card_units_eq_totient]
  calc
    _ ≤ P.q₁ (22 * D.e) * D.x₁ := by
      rw [mul_comm 16]
      exact Nat.mul_le_mul (Nat.totient_le _) hx₁
    _ ≤ D.b := Nat.le_of_dvd D.b_pos D.order_mul_dvd_b

private theorem good_tuple_primitive_budget {p : ℕ} (hp : p ≤ D.b ^ 11) :
    let r : ℕ := 3 ^ D.e'
    2 * (r : ℝ) * (2 * r * log p + 1) * (10 * log (D.b : ℝ)) ≤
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
  have hscale : 4096 * log (D.b : ℝ) ^ 2 ≤ x := calc
    _ ≤ log (D.b : ℝ) ^ 4 := by
      rw [pow_mul _ 2 2, sq (log (D.b : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [show (64 : ℝ) ^ 2 = 4096 by norm_num] using
          pow_le_pow_left₀ (by norm_num) hb 2) (sq_nonneg _)
    _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := D.log_b_pow_le
  calc
    _ ≤ 2 * (3 * (x : ℝ) ^ 5) * (2 * (3 * (x : ℝ) ^ 5) * (11 * log (D.b : ℝ)) +
        (x : ℝ) ^ 5 * log (D.b : ℝ)) * (10 * log (D.b : ℝ)) := by
      gcongr
    _ = (x : ℝ) ^ 10 * (4020 * log (D.b : ℝ) ^ 2) := by ring
    _ ≤ (x : ℝ) ^ 10 * x := by gcongr; linarith only [hscale, sq_nonneg (log (D.b : ℝ))]
    _ ≤ _ := by
      rw [← pow_succ, Fintype.card_congr (P.hostPlaceEquiv _), ZMod.card_units_eq_totient,
        P.totient_q₁]
      exact_mod_cast (dyadicTower_bounds D.length_mem.1 D.length_mem.2).1.trans
        ((two_pow_le_towerDeg _).trans
          (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr P.q₀_pos)))

private theorem good_tuple_allowed_budget {p : ℕ} (hp : D.b ^ 10 ≤ p) :
    let f := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
    let r : ℕ := 3 ^ D.e'
    (f : ℝ) * ((1 + P.q₂ (22 * D.e) + 2 * r) / (p : ℝ)) ≤ 1 / (4 * (D.b : ℝ) ^ 8) := by
  intro f r
  have hb : 1 ≤ (D.b : ℝ) := Nat.one_le_cast.mpr D.b_pos
  have hp' : (D.b : ℝ) ^ 10 ≤ p := by exact_mod_cast hp
  have hf : 16 * (f : ℝ) ≤ D.b := by exact_mod_cast D.host_place_count_mul_sixteen_le
  have hlogx := log_le_log (Nat.cast_pos.mpr D.x_pos)
    (Nat.cast_le.mpr D.x_le_x₁_and_x₁_le_b.1)
  have hx := D.three_pow_eight_le_cutoff
  have hx' : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr (by omega)
  have hlogx₁ : 1 ≤ log (D.x₁ : ℝ) := (le_log_iff_exp_le (Nat.cast_pos.mpr D.x₁_pos)).mpr
    (exp_one_lt_three.le.trans (Nat.cast_le.mpr ((by omega : 3 ≤ x).trans D.x_le_x₁_and_x₁_le_b.1)))
  have hq₂pos : (0 : ℝ) < P.q₂ (22 * D.e) := by
    rw [P.q₂_def, Nat.cast_pow, Nat.cast_mul]
    exact pow_pos (mul_pos (Nat.cast_pos.mpr P.q₀_pos) (Nat.cast_pos.mpr P.prime_d.pos)) _
  have hq : (P.q₂ (22 * D.e) : ℝ) ≤ D.b :=
    (log_le_log_iff hq₂pos (Nat.cast_pos.mpr D.b_pos)).mp <| calc
      _ ≤ log (x : ℝ) ^ 2 := D.log_q₂_le_log_cutoff_sq
      _ ≤ log (D.x₁ : ℝ) ^ 2 := pow_le_pow_left₀ (log_nonneg hx') hlogx 2
      _ ≤ log (D.x₁ : ℝ) ^ 6 := pow_le_pow_right₀ hlogx₁ (by decide)
      _ ≤ log (D.b : ℝ) := D.log_x₁_pow_le
  have hr : r ≤ D.b := calc
    _ ≤ 3 * x ^ 5 := D.rank_mem.2
    _ ≤ x ^ 6 := by rw [pow_succ' x 5]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ D.b := D.pow_x_le_b (by decide)
  have hr' : (r : ℝ) ≤ D.b := Nat.cast_le.mpr hr
  calc
    _ ≤ (D.b / 16 : ℝ) * (4 * D.b / (D.b : ℝ) ^ 10) := by
      gcongr
      · linarith
      · linarith
    _ = _ := by field_simp; ring

private theorem good_tuple_loss_le {p : ℕ} (hp : D.b ^ 10 ≤ p) :
    let f := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
    let ε : ℝ := (1 + P.q₂ (22 * D.e) + 2 * (3 ^ D.e' : ℕ)) / p
    ε ≤ 1 ∧ f * ε + exp (-(10 * log (D.b : ℝ))) ≤ 1 / (2 * (D.b : ℝ) ^ 8) := by
  intro f ε
  have hallow : (f : ℝ) * ε ≤ 1 / (4 * (D.b : ℝ) ^ 8) := D.good_tuple_allowed_budget hp
  have hf : 1 ≤ (f : ℝ) := by
    dsimp only [f]
    rw [Fintype.card_congr (P.hostPlaceEquiv _), ZMod.card_units_eq_totient]
    exact Nat.one_le_cast.mpr (Nat.totient_pos.mpr (P.q₁_pos _))
  have hb : (4 : ℝ) ≤ D.b := by linarith [D.sixty_four_le_log_b, log_le_self (Nat.cast_nonneg D.b)]
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ f * ε := le_mul_of_one_le_left (by dsimp [ε]; positivity) hf
      _ ≤ _ := hallow
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by
        have h : (1 : ℝ) ≤ (D.b : ℝ) ^ 8 := one_le_pow₀ (by linarith)
        linarith)
  · have hprim : exp (-(10 * log (D.b : ℝ))) ≤ 1 / (4 * (D.b : ℝ) ^ 8) := by
      rw [exp_neg, ← Nat.cast_ofNat (R := ℝ) (n := 10), exp_natCast_mul,
        exp_log (Nat.cast_pos.mpr D.b_pos), ← one_div]
      gcongr
      rw [show (10 : ℕ) = 2 + 8 by decide, pow_add]
      gcongr
      nlinarith only [hb, sq_nonneg ((D.b : ℝ) - 4)]
    exact (add_le_add hallow hprim).trans_eq (by ring)

open scoped Classical in
/-- Suppose the fields `K w` all have `p` elements with `p ∈ [b¹⁰, b¹¹]`, and there is one
index per infinite place of the host in cardinality. Sum the Green tuple elements for good
labels of degree `r = 3 ^ e'` and root-exclusion modulus `q₂`. The real part of the identity
coefficient of the complement of this sum is at most `1/(2b⁸)` when the labels split in the
extensions `L w` used for the Green characters.

Each good tuple contributes at least `((1 - r / p) / p ^ r) ^ Fintype.card ι`, without needing
the character injectivity assumptions for idempotency. The intended application takes `K w` to
be the selected residue fields above one auxiliary prime. -/
theorem re_coeff_one_sub_sum_good_tuple_idempotent_le {ι : Type*} [Fintype ι]
    {K L : ι → Type*} [∀ w, Field (K w)] [∀ w, Finite (K w)]
    [∀ w, Field (L w)] [∀ w, Algebra (K w) (L w)]
    (T : ∀ w, MulChar (L w) ℂ) {p : ℕ}
    (hp : p ∈ Icc (D.b ^ 10) (D.b ^ 11)) (hK : ∀ w, Nat.card (K w) = p)
    (hι : Fintype.card ι = Fintype.card (InfinitePlace (P.hostField (22 * D.e)))) :
    let r : ℕ := 3 ^ D.e'
    let s := (finite_setOf_natDegree_eq_and_isGoodTuple (K := K) (P.q₂ (22 * D.e)) r).toFinset
    (∀ c ∈ s, ∀ w, ((c w).map (algebraMap (K w) (L w))).Splits) →
      ((1 - ∑ c ∈ s, tupleIdempotent T (Fin r) c).coeff 1).re ≤ 1 / (2 * (D.b : ℝ) ^ 8) := by
  intro r s hsplit
  let wt : ℝ := (1 - r / (p : ℝ)) / (p : ℝ) ^ r
  have ⟨hε, hbudget⟩ := D.good_tuple_loss_le hp.1
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr ((pow_pos D.b_pos _).trans_le hp.1)
  have hnum := (div_le_one hp₀).mp hε
  have hwt : 0 ≤ wt :=
    div_nonneg (sub_nonneg.mpr ((div_le_one hp₀).mpr (by
      dsimp only [r]
      linarith only [hnum, Nat.cast_nonneg (α := ℝ) (P.q₂ (22 * D.e)),
        Nat.cast_nonneg (α := ℝ) (3 ^ D.e')]))) (by positivity)
  have htuple (c : ∀ w, (K w)[X]) (hc : c ∈ s) :
      wt ^ Fintype.card ι ≤ ((tupleIdempotent T (Fin r) c).coeff 1).re := by
    have hc' : (∀ w, (c w).natDegree = r) ∧ IsGoodTuple (P.q₂ (22 * D.e)) c :=
      (Set.Finite.mem_toFinset _).mp hc
    have hlabel w := (isAllowedLabel_iff.mp ((isGoodTuple_iff.mp hc'.2).1 w)).1
    have hdeg w : (c w).natDegree = Fintype.card (Fin r) := by simpa using hc'.1 w
    rw [re_coeff_one_tupleIdempotent T (hsplit c hc), ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hwt) fun w _ ↦ ?_
    simpa only [wt, Fintype.card_fin, hK w] using
      one_sub_div_div_pow_le_labelIdempotent_coeff_one_re (T w) (hlabel w) (hdeg w) (hsplit c hc w)
  have hsum := Finset.sum_le_sum htuple
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hq : P.q₂ (22 * D.e) ≠ 0 := by
    rw [P.q₂_def]
    exact pow_ne_zero _ (Nat.mul_ne_zero P.q₀_ne_zero P.prime_d.ne_zero)
  have hcount := one_sub_ncard_isGoodTuple_mul_le hK hq (r := r)
    (pow_pos (by decide) _) le_rfl hε (by rw [hι]; exact D.good_tuple_primitive_budget hp.2)
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_natDegree_eq_and_isGoodTuple _ r)] at hcount
  simp only [MonoidAlgebra.coeff_sub_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_one_one, Complex.sub_re, Complex.one_re, Complex.re_sum]
  rw [hι] at hcount hsum
  dsimp only [s, wt, r] at hcount hsum ⊢
  linarith only [hcount, hsum, hbudget]

end TauCeti.OneSidedBound.AdmissibleData
