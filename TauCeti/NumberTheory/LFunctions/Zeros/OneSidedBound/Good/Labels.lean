/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.SecondMoment.GoodTuple
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Idempotent
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Ranks
import TauCeti.NumberTheory.SecondMoment.BadShare

/-!
# Good-label weights at admissible scales

For fields of common size `q ∈ [b¹⁰, b¹¹]`, the good polynomial tuples of degree `r = 3 ^ e'`
for the root-exclusion modulus `q₂(22e)` have total weight at least `1 - 1/(2b⁸)`. Each tuple
is assigned weight `((1 - r / q) / q ^ r) ^ f`, where `f` is the number of indices, equal to
the number of infinite places of the cyclotomic host. This count does not need splitting
extensions or Green characters.

For fields of size `p ∈ [b¹⁰, b¹¹]`, indexed by as many indices as the host has infinite places,
the good tuples of degree `3 ^ e'` for modulus `q₂` have summed Green identity coefficient with
real part at least `1 - 1/(2b⁸)` when the labels split in the chosen extensions. This is the loss
bound for the good-form projection in the Poincaré second moment.
`re_coeff_one_sub_sum_good_tuple_idempotent_auxiliary_le` applies it to the actual selected
residue fields above either auxiliary prime, using their algebraic closures.

The estimate follows `New.Data.re_coeff_one_sub_goodIdempotentAbove_le`, the coefficient bound
used in `New.Data.bad_types_rare`, in lsernau/grh-lean (`72fead1`,
`grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open NumberField Polynomial Real Set TauCeti.HallAlgebra TauCeti.SecondMoment
open scoped BigOperators NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

private theorem log_q₂_le_log_cutoff_sq : log (P.q₂ (22 * D.e) : ℝ) ≤ log (x : ℝ) ^ 2 := by
  have hL : 0 < log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  have hx := D.three_pow_eight_le_cutoff
  have hlogx : 1 ≤ log (x : ℝ) := (le_log_iff_exp_le (Nat.cast_pos.mpr D.x_pos)).mpr
    (exp_one_lt_three.le.trans (Nat.cast_le.mpr (by omega : (3 : ℕ) ≤ x)))
  have hparams : max (P.d : ℝ) (P.q₀ : ℝ) ≤ log D.b := (le_max_right _ _).trans D.max_le_log_b
  have hq : (P.q₀ : ℝ) ≤ log D.b := (le_max_right _ _).trans hparams
  have hd : (P.d : ℝ) ≤ log D.b := (le_max_left _ _).trans hparams
  have hlog := log_le_log (pow_pos hL 100) D.log_b_pow_le
  norm_num only [log_pow, Nat.cast_ofNat] at hlog
  have hqlog := log_le_log (Nat.cast_pos.mpr P.q₀_pos) hq
  have hdlog := log_le_log (Nat.cast_pos.mpr P.prime_d.pos) hd
  calc
    log (P.q₂ (22 * D.e) : ℝ) = ((22 * D.e + 6 : ℕ) : ℝ) * (log P.q₀ + log P.d) := by
      simp only [P.q₂_def, Nat.cast_pow, Nat.cast_mul, log_pow,
        log_mul (Nat.cast_ne_zero.mpr P.q₀_ne_zero) (Nat.cast_ne_zero.mpr P.prime_d.ne_zero)]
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

private theorem mul_mul_log_b_le_host_place_count {p : ℕ} (hp : p ≤ D.b ^ 11) :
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
      rw [← pow_succ, Fintype.card_congr (P.hostPlaceEquiv _), ZMod.card_units_eq_totient]
      exact_mod_cast D.pow_eleven_le_towerDeg.trans (P.towerDeg_le_totient_q₁ _)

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
  have hq₂pos : (0 : ℝ) < P.q₂ (22 * D.e) := Nat.cast_pos.mpr (P.q₂_pos _)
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

private theorem good_tuple_combined_loss_le {p : ℕ} (hp : D.b ^ 10 ≤ p) :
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
  · have hprim : exp (-(10 * log (D.b : ℝ))) ≤ 1 / (4 * (D.b : ℝ) ^ 8) := calc
      _ = 1 / (D.b : ℝ) ^ 10 := by
        have he : exp (10 * log (D.b : ℝ)) = (D.b : ℝ) ^ 10 := by
          simpa only [Nat.cast_ofNat, exp_log (Nat.cast_pos.mpr D.b_pos)] using
            exp_natCast_mul 10 (log (D.b : ℝ))
        rw [exp_neg, he, one_div]
      _ ≤ _ := by
        gcongr
        calc
          4 * (D.b : ℝ) ^ 8 ≤ (D.b : ℝ) ^ 2 * (D.b : ℝ) ^ 8 := by
            gcongr
            nlinarith only [hb, sq_nonneg ((D.b : ℝ) - 4)]
          _ = (D.b : ℝ) ^ 10 := (pow_add _ 2 8).symm
    exact (add_le_add hallow hprim).trans_eq (by ring)

/-- Let the fields `K w` all have size `q ∈ [b¹⁰, b¹¹]`, and let the number of indices `f`
equal the number of infinite places of the cyclotomic host. For good polynomial tuples of
degree `r = 3 ^ e'` and root-exclusion modulus `q₂(22e)`, one minus their count times the
per-tuple weight `((1 - r / q) / q ^ r) ^ f` is at most `1/(2b⁸)`.

The intended application takes `K w` to be the selected residue fields above `p₀` or `p₁`. -/
theorem one_sub_ncard_isGoodTuple_mul_le_admissible {ι : Type*} [Fintype ι]
    {K : ι → Type*} [∀ w, Field (K w)] {q : ℕ}
    (hq : q ∈ Icc (D.b ^ 10) (D.b ^ 11)) (hK : ∀ w, Nat.card (K w) = q)
    (hι : Fintype.card ι = Fintype.card (InfinitePlace (P.hostField (22 * D.e)))) :
    let r : ℕ := 3 ^ D.e'
    1 - {c : ∀ w, (K w)[X] | (∀ w, (c w).natDegree = r) ∧ IsGoodTuple (P.q₂ (22 * D.e)) c}.ncard *
      ((1 - r / (q : ℝ)) / (q : ℝ) ^ r) ^ Fintype.card ι ≤ 1 / (2 * (D.b : ℝ) ^ 8) := by
  intro r
  have hq₀ : 0 < q := (pow_pos D.b_pos _).trans_le hq.1
  let (w : ι) : Finite (K w) := Nat.finite_of_card_ne_zero (hK w ▸ hq₀.ne')
  have ⟨hε, hbudget⟩ := D.good_tuple_combined_loss_le hq.1
  have hprim := D.mul_mul_log_b_le_host_place_count hq.2
  rw [← hι] at hprim hbudget
  exact (one_sub_ncard_isGoodTuple_mul_le hK (P.q₂_pos _).ne' (pow_pos (by decide) _)
    le_rfl hε hprim).trans hbudget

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
  have hrp : (r : ℝ) / p ≤ 1 :=
    (div_le_div_of_nonneg_right (by linarith : (r : ℝ) ≤ 1 + P.q₂ (22 * D.e) + 2 * r)
      p.cast_nonneg).trans (D.good_tuple_combined_loss_le hp.1).1
  have hcount := D.one_sub_ncard_isGoodTuple_mul_le_admissible hp hK hι
  dsimp only at hcount
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_natDegree_eq_and_isGoodTuple _ r)] at hcount
  have hcoeff := re_coeff_one_sub_sum_tupleIdempotent_le_one_sub_card_mul T (Fin r) hK
    (by simpa only [Fintype.card_fin] using hrp) s (fun c hc w ↦ by
      obtain ⟨hdeg, hgood⟩ := (Set.Finite.mem_toFinset _).mp hc
      exact ⟨(isAllowedLabel_iff.mp ((isGoodTuple_iff.mp hgood).1 w)).1,
        (hdeg w).trans (Fintype.card_fin r).symm⟩) hsplit
  rw [Fintype.card_fin] at hcoeff
  exact hcoeff.trans hcount

open scoped Classical in
/-- At the selected places above either auxiliary prime `p`, the complement of the sum of
Green tuple elements for good labels of degree `3 ^ e'` and modulus `q₂(22e)` has real identity
coefficient at most `1/(2b⁸)`. The label characters are taken over the algebraic closures of
the actual residue fields; no character injectivity is needed for this coefficient estimate. -/
theorem re_coeff_one_sub_sum_good_tuple_idempotent_auxiliary_le {p : ℕ}
    (hp : p = D.p₀ ∨ p = D.p₁) :
    let ι := ↥(D.auxiliaryPrimePlaces.filter (fun w ↦ w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})))
    let k := fun w : ι ↦ 𝓞 (P.hostField (22 * D.e)) ⧸ w.val.asIdeal
    let _ : ∀ w : ι, Field (k w) := fun w ↦ Ideal.Quotient.field w.val.asIdeal
    let _ : ∀ w : ι, Finite (k w) := fun w ↦ Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
    let r : ℕ := 3 ^ D.e'
    let s := (finite_setOf_natDegree_eq_and_isGoodTuple (K := k) (P.q₂ (22 * D.e)) r).toFinset
    ∀ T : ∀ w, MulChar (AlgebraicClosure (k w)) ℂ,
      ((1 - ∑ c ∈ s, tupleIdempotent T (Fin r) c).coeff 1).re ≤ 1 / (2 * (D.b : ℝ) ^ 8) := by
  intro ι k _ _ _ _ T
  have hpI : p ∈ Icc (D.b ^ 10) (D.b ^ 11) := hp.elim (· ▸ D.p₀_mem) (· ▸ D.p₁_mem)
  have hcard (w : ι) : Nat.card (k w) = p := by
    have : w.val.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := (Finset.mem_filter.mp w.prop).2
    exact (Ideal.absNorm_eq_natCard w.val.asIdeal).symm.trans
      (D.absNorm_eq_of_liesOver_auxiliary hp w.val)
  have hι : Fintype.card ι = Fintype.card (InfinitePlace (P.hostField (22 * D.e))) :=
    (Fintype.card_coe _).trans (D.card_filter_auxiliaryPrimePlaces_liesOver hp)
  exact D.re_coeff_one_sub_sum_good_tuple_idempotent_le T hpI hcard hι
    (fun c _ w ↦ IsAlgClosed.splits ((c w).map _))

end TauCeti.OneSidedBound.AdmissibleData
