/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# Bounded monomial counts

This file defines `TauCeti.monomialCount q n d`, the number of exponent vectors `e : Fin n → Fin q`
whose coordinate sum is at most `d`, and proves its basic identities and estimates:

* `TauCeti.monomialCount_def`: filtered-cardinality formula for `monomialCount`.
* `TauCeti.monomialCount_eq_sum_piAntidiag` and `TauCeti.monomialCount_three_eq_sum`:
  multinomial and trinomial expansions.
* `TauCeti.pow_sub_monomialCount_le`: complement bound
  `q ^ n - m(q, n, d) ≤ m(q, n, (q - 1) n - d)`.
* `TauCeti.monomialCount_mul_rpow_le`: generating-function estimate
  `m(q, n, D) * x ^ D ≤ (∑ j < q, x ^ j) ^ n` for `0 ≤ x ≤ 1`.
* `TauCeti.finrank_restrictDegree_inf_restrictTotalDegree_eq_monomialCount`:
  dimension of polynomials of partial degree at most `q - 1` and total degree at most `d`.
-/

noncomputable section

public section

open Finset
open scoped Nat

namespace TauCeti

/-- The number of exponent vectors `e : Fin n → Fin q` with coordinate sum at most `d`, i.e.,
monomials in `n` variables of degree at most `q - 1` in each variable and total degree at most
`d`. -/
def monomialCount (q n : ℕ) (d : ℝ) : ℕ :=
  #{e : Fin n → Fin q | ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d}

/-- Defining formula for `monomialCount` as a filtered cardinality over `Fin n → Fin q`. -/
theorem monomialCount_def (q n : ℕ) (d : ℝ) :
    monomialCount q n d = #{e : Fin n → Fin q | ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d} := by
  rfl

/-- `monomialCount` is monotone in the degree bound `d`. -/
theorem monomialCount_mono {q n : ℕ} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    monomialCount q n d₁ ≤ monomialCount q n d₂ := by
  rw [monomialCount_def, monomialCount_def]
  refine card_le_card fun e he => ?_
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  exact he.trans hd

/-- `monomialCount q n d` is at most `q ^ n`. -/
theorem monomialCount_le_pow (q n : ℕ) (d : ℝ) : monomialCount q n d ≤ q ^ n := by
  rw [monomialCount_def]
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For a nonnegative real degree bound `d`, `monomialCount` does not change when `d` is replaced
by `⌊d⌋₊`. -/
@[simp]
theorem monomialCount_floor_eq {q n : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    monomialCount q n (Nat.floor d) = monomialCount q n d := by
  simp only [monomialCount_def]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, Nat.cast_le, Nat.le_floor_iff hd]

/-- For a negative degree bound `d`, `monomialCount q n d = 0`. -/
@[simp]
theorem monomialCount_eq_zero_of_lt_zero {q n : ℕ} {d : ℝ} (hd : d < 0) :
    monomialCount q n d = 0 := by
  rw [monomialCount_def, card_eq_zero, filter_eq_empty_iff]
  intro e _
  linarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin n, (e i : ℕ))]

/-- For `q = 0` and `1 ≤ n`, there are no exponent vectors `Fin n → Fin 0`, so `monomialCount`
is `0`. -/
@[simp]
theorem monomialCount_zero_left {n : ℕ} (hn : 1 ≤ n) (d : ℝ) : monomialCount 0 n d = 0 := by
  have : IsEmpty (Fin n → Fin 0) := ⟨fun e => Fin.elim0 (e ⟨0, hn⟩)⟩
  rw [monomialCount_def, card_eq_zero]
  exact eq_empty_of_isEmpty _

/-- For `1 ≤ q` and `0 ≤ d < 1`, the only allowed monomial is the constant `1`, so
`monomialCount q n d = 1`. -/
@[simp]
theorem monomialCount_eq_one {q n : ℕ} {d : ℝ} (hq : 1 ≤ q) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    monomialCount q n d = 1 := by
  rw [monomialCount_def]
  let z : Fin n → Fin q := fun _ => ⟨0, hq⟩
  have heq : univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d) = {z} := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro he
      have hsum0 : ∑ i : Fin n, (e i : ℕ) = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ ((∑ i : Fin n, (e i : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
        linarith
      ext i
      exact sum_eq_zero_iff.mp hsum0 i (mem_univ i)
    · rintro rfl
      simpa [z] using hd0
  rw [heq, card_singleton]

/-- For `1 ≤ q` and degree bound `0`, `monomialCount q n 0 = 1`. -/
theorem monomialCount_zero_degree {q n : ℕ} (hq : 1 ≤ q) : monomialCount q n 0 = 1 :=
  monomialCount_eq_one hq le_rfl one_pos

/-- Saturation of `monomialCount`: once `((q : ℝ) - 1) * n ≤ d`, every exponent vector
`e : Fin n → Fin q` satisfies the total-degree bound, so `monomialCount q n d = q ^ n`. -/
@[simp]
theorem monomialCount_eq_pow {q n : ℕ} {d : ℝ} (hd : ((q : ℝ) - 1) * n ≤ d) :
    monomialCount q n d = q ^ n := by
  rw [monomialCount_def]
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : (0 : ℝ) ≤ d := by simpa using hd
      simp [h0]
    · have : IsEmpty (Fin n → Fin 0) := ⟨fun e => Fin.elim0 (e ⟨0, Nat.pos_of_ne_zero hn0⟩)⟩
      have hemp : univ.filter (fun e : Fin n → Fin 0 => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d) = ∅ :=
        eq_empty_of_isEmpty _
      rw [hemp, card_empty, zero_pow hn0]
  · have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have huniv : univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d) =
        univ := by
      refine filter_true_of_mem fun e _ => ?_
      have hle : ∑ i : Fin n, (e i : ℕ) ≤ (q - 1) * n := by
        calc ∑ i : Fin n, (e i : ℕ) ≤ ∑ _i : Fin n, (q - 1) := sum_le_sum fun i _ => by omega
          _ = (q - 1) * n := by rw [sum_const, card_fin, smul_eq_mul, mul_comm]
      have hcast : ((∑ i : Fin n, (e i : ℕ) : ℕ) : ℝ) ≤ ((q : ℝ) - 1) * n := by
        rw [← Nat.cast_one, ← Nat.cast_sub hq, ← Nat.cast_mul]
        exact_mod_cast hle
      exact hcast.trans hd
    rw [huniv, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Complement bound for `monomialCount`: `q ^ n - m(q, n, d) ≤ m(q, n, (q - 1)n - d)`. -/
theorem pow_sub_monomialCount_le (q n : ℕ) (d : ℝ) :
    q ^ n - monomialCount q n d ≤ monomialCount q n (((q : ℝ) - 1) * n - d) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases eq_or_ne n 0 with rfl | hn0
    · by_cases hd : 0 ≤ d
      · simp [hd]
      · simp [le_of_not_ge hd]
    · simp [hn0, Nat.one_le_iff_ne_zero.mpr hn0]
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  let f : (Fin n → Fin q) → (Fin n → Fin q) := fun e i => ⟨q - 1 - e i, by omega⟩
  have hf : Function.Involutive f := fun e => by ext i; simp [f]; omega
  have hle (e : Fin n → Fin q) : ∑ i : Fin n, (e i : ℕ) ≤ (q - 1) * n := by
    calc ∑ i : Fin n, (e i : ℕ) ≤ ∑ _i : Fin n, (q - 1) := sum_le_sum fun i _ => by omega
      _ = (q - 1) * n := by rw [sum_const, card_fin, smul_eq_mul, mul_comm]
  have hsum (e : Fin n → Fin q) :
      ∑ i : Fin n, (f e i : ℕ) = (q - 1) * n - ∑ i : Fin n, (e i : ℕ) := by
    have hadd : ∑ i : Fin n, (f e i : ℕ) + ∑ i : Fin n, (e i : ℕ) = (q - 1) * n := by
      rw [← sum_add_distrib]
      calc ∑ i : Fin n, ((f e i : ℕ) + (e i : ℕ)) = ∑ _i : Fin n, (q - 1) :=
            sum_congr rfl fun i _ => by simp [f]; omega
        _ = (q - 1) * n := by rw [sum_const, card_fin, smul_eq_mul, mul_comm]
    omega
  have huniv : q ^ n = #(univ : Finset (Fin n → Fin q)) := by simp [Fintype.card_fin]
  have hsub : q ^ n - monomialCount q n d =
      #{e : Fin n → Fin q | ¬ (((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d)} := by
    rw [monomialCount_def, huniv, ← card_sdiff_of_subset (subset_univ _), sdiff_eq_filter]
    simp
  rw [hsub, monomialCount_def]
  refine card_le_card_of_injOn f (fun e he => ?_) hf.injective.injOn
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_le] at he ⊢
  rw [hsum, Nat.cast_sub (hle e), Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
  linarith

/-- Multinomial expansion of `monomialCount q n d` over tuples `k : Fin q → ℕ` summing to
`n` with weighted sum `∑ j, j * k j ≤ d`. -/
theorem monomialCount_eq_sum_piAntidiag (q n : ℕ) (d : ℝ) :
    monomialCount q n d =
      ∑ k ∈ (piAntidiag (univ : Finset (Fin q)) n).filter
        (fun k => ((∑ j : Fin q, (j : ℕ) * k j : ℕ) : ℝ) ≤ d), Nat.multinomial univ k := by
  classical
  let c (e : Fin n → Fin q) : Fin q → ℕ := fun j => #{i : Fin n | e i = j}
  have hc_mem (e : Fin n → Fin q) : c e ∈ piAntidiag (univ : Finset (Fin q)) n := by
    rw [mem_piAntidiag]
    refine ⟨?_, fun j _ => mem_univ j⟩
    calc ∑ j : Fin q, #{i : Fin n | e i = j}
        = ∑ j ∈ (univ : Finset (Fin q)), ∑ i ∈ univ, if e i = j then 1 else 0 := by
          simp only [card_filter]
      _ = ∑ i : Fin n, ∑ j : Fin q, if e i = j then 1 else 0 := sum_comm
      _ = n := by simp
  have hdeg (e : Fin n → Fin q) :
      ∑ i : Fin n, (e i : ℕ) = ∑ j : Fin q, (j : ℕ) * c e j := by
    calc ∑ i : Fin n, (e i : ℕ)
        = ∑ i : Fin n, ∑ j : Fin q, if e i = j then (j : ℕ) else 0 :=
          sum_congr rfl fun i _ => by simp
      _ = ∑ j : Fin q, ∑ i : Fin n, if e i = j then (j : ℕ) else 0 := sum_comm
      _ = ∑ j : Fin q, (j : ℕ) * c e j := sum_congr rfl fun j _ => by
          rw [← sum_filter]
          simp only [sum_const, smul_eq_mul, c]
          rw [mul_comm]
  rw [monomialCount_def]
  have hmaps : ∀ e ∈ univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d),
      c e ∈ (piAntidiag (univ : Finset (Fin q)) n).filter
        (fun k => ((∑ j : Fin q, (j : ℕ) * k j : ℕ) : ℝ) ≤ d) := fun e he =>
    mem_filter.mpr ⟨hc_mem e, by rw [← hdeg e]; exact (mem_filter.mp he).2⟩
  rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_filter.mp hk
  have hk_card : k ∈ piAntidiag (univ : Finset (Fin q)) (Fintype.card (Fin n)) := by
    simpa [Fintype.card_fin] using hk'.1
  rw [← TauCeti.card_filter_count_eq_multinomial hk_card, card_eq_sum_ones]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
  rw [hdeg e]
  dsimp only [c]
  simp only [congr_fun h]
  exact hk'.2

/-- Over `Fin 3`, `monomialCount 3 n d` equals the sum of trinomial coefficients
`n! / (a! b! c!)` with `a + b + c = n` and `b + 2c ≤ d`. -/
theorem monomialCount_three_eq_sum (n : ℕ) (d : ℝ) :
    monomialCount 3 n d =
      ∑ x ∈ (range (n + 1) ×ˢ (range (n + 1) ×ˢ range (n + 1))).filter
        (fun x => x.1 + x.2.1 + x.2.2 = n ∧ ((x.2.1 + 2 * x.2.2 : ℕ) : ℝ) ≤ d),
        n ! / (x.1 ! * x.2.1 ! * x.2.2 !) := by
  rw [monomialCount_eq_sum_piAntidiag]
  refine sum_nbij' (fun k => (k 0, (k 1, k 2))) (fun x => ![x.1, x.2.1, x.2.2])
    (fun k hk => ?_) (fun x hx => ?_) (fun _ _ => ?_) (fun _ _ => rfl) (fun k hk => ?_)
  · simp only [mem_filter, mem_piAntidiag, mem_product, mem_range, Fin.sum_univ_three] at hk ⊢
    rcases hk with ⟨⟨hsum, _⟩, hdeg⟩
    refine ⟨⟨by omega, by omega, by omega⟩, hsum, ?_⟩
    simpa [Nat.zero_mul, zero_add, one_mul] using hdeg
  · simp only [mem_filter, mem_product, mem_range, mem_piAntidiag, Fin.sum_univ_three] at hx ⊢
    rcases hx with ⟨_, hsum, hdeg⟩
    refine ⟨⟨by simpa using hsum, fun j _ => mem_univ j⟩, ?_⟩
    simpa [Nat.zero_mul, zero_add, one_mul] using hdeg
  · ext j
    fin_cases j <;> rfl
  · have hsum : k 0 + k 1 + k 2 = n := by
      have hk' := (mem_piAntidiag.mp (mem_filter.mp hk).1).1
      simpa [Fin.sum_univ_three] using hk'
    have hkeq : k = ![k 0, k 1, k 2] := by ext j; fin_cases j <;> rfl
    conv_lhs => rw [hkeq, Nat.multinomial_univ_three, hsum]

/-- For `0 ≤ x ≤ 1` and any real degree threshold `D`, the weighted monomial count
`m(q, n, D) * x ^ D` is bounded by `(∑ j < q, x ^ j) ^ n`. -/
theorem monomialCount_mul_rpow_le (q n : ℕ) (D : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (monomialCount q n D : ℝ) * x ^ D ≤ (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by
  by_cases hx0 : x = 0
  · subst hx0
    rcases lt_trichotomy D 0 with hD | rfl | hD
    · rw [monomialCount_eq_zero_of_lt_zero hD, Nat.cast_zero, zero_mul]
      exact pow_nonneg (sum_nonneg fun _ _ => pow_nonneg le_rfl _) _
    · rcases eq_or_ne q 0 with rfl | hq0
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · simp [hn0]
      · have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        have hsum : (∑ j : Fin q, (0 : ℝ) ^ (j : ℕ)) = 1 := by
          rw [sum_eq_single ⟨0, hq⟩]
          · simp
          · intro b _ hb; simp [Fin.ext_iff.not.mp hb]
          · intro h; exact absurd (mem_univ _) h
        simp [monomialCount_zero_degree hq, hsum]
    · rw [Real.zero_rpow hD.ne', mul_zero]
      exact pow_nonneg (sum_nonneg fun _ _ => pow_nonneg le_rfl _) _
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hterm (e : Fin n → Fin q) (he : ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D) :
        x ^ D ≤ ∏ i : Fin n, x ^ (e i : ℕ) := by
      calc x ^ D ≤ x ^ ((∑ i, (e i : ℕ) : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hxpos hx1 he
        _ = x ^ (∑ i, (e i : ℕ)) := Real.rpow_natCast x _
        _ = ∏ i : Fin n, x ^ (e i : ℕ) := (prod_pow_eq_pow_sum _ _ _).symm
    calc (monomialCount q n D : ℝ) * x ^ D
        = ∑ _e ∈ univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D),
            x ^ D := by simp [monomialCount_def]
      _ ≤ ∑ e ∈ univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D),
            ∏ i : Fin n, x ^ (e i : ℕ) := sum_le_sum fun e he => hterm e (mem_filter.mp he).2
      _ ≤ ∑ e : Fin n → Fin q, ∏ i : Fin n, x ^ (e i : ℕ) :=
          sum_le_univ_sum_of_nonneg fun e => prod_nonneg fun _ _ => pow_nonneg hx _
      _ = ∏ _i : Fin n, ∑ j : Fin q, x ^ (j : ℕ) :=
          (Fintype.prod_sum (fun (_ : Fin n) (j : Fin q) => x ^ (j : ℕ))).symm
      _ = (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by simp

/-- For any commutative semiring `R` satisfying the strong rank condition and any `1 ≤ q`, the
polynomials in `n` variables of partial degree at most `q - 1` and total degree at most `d` have
`R`-rank equal to `monomialCount q n d`. -/
theorem finrank_restrictDegree_inf_restrictTotalDegree_eq_monomialCount (R : Type*) [CommSemiring R]
    [StrongRankCondition R] {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    Module.finrank R
      (↥(MvPolynomial.restrictDegree (Fin n) R (q - 1) ⊓
          MvPolynomial.restrictTotalDegree (Fin n) R d)) =
      monomialCount q n d := by
  classical
  rw [TauCeti.finrank_restrictDegree_inf_restrictTotalDegree, monomialCount_def,
    ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun s => ⟨fun i => ⟨s.val i, by have := s.prop.1 i; omega⟩, by
        simp only [mem_filter, mem_univ, true_and]
        rw [← Finsupp.sum_fintype s.val (fun _ e => e) (fun _ => rfl)]
        exact_mod_cast s.prop.2⟩
      invFun := fun e => ⟨Finsupp.equivFunOnFinite.symm (fun i => (e.val i : ℕ)), by
        have he := (mem_filter.mp e.prop).2
        refine ⟨fun i => by simp; omega, ?_⟩
        rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl)]
        simpa using (Nat.cast_le (α := ℝ)).mp he⟩
      left_inv := fun s => by ext i; simp
      right_inv := fun e => by ext i; simp }

end TauCeti
