/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Defs
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.FieldTheory.Finite.Polynomial
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The polynomial method for three-term progressions and cap sets

This file proves the Croot–Lev–Pach lemma in the form of Ellenberg and Gijswijt, the
Ellenberg–Gijswijt theorem over arbitrary finite fields, the resulting bound for `ThreeAPFree`
sets in `𝔽_qⁿ`, the exponential bound in `𝔽_qⁿ`, and its specialization to cap sets in `𝔽₃ⁿ`.

## Main definitions

* `TauCeti.monomialCount`: the number `m(q, n, d)` of exponent vectors `e : Fin n → Fin q` with
  total degree at most `d`.

## Main results

* `TauCeti.card_filter_eval_ne_zero_le`: the Croot–Lev–Pach lemma in the form of Ellenberg and
  Gijswijt.
* `TauCeti.card_le_three_mul_monomialCount`: the Ellenberg–Gijswijt theorem.
* `TauCeti.card_le_of_threeAPFree`: the monomial-count bound for `ThreeAPFree` subsets of `𝔽_qⁿ`.
* `TauCeti.card_le_of_threeAPFree_sum_pow_div`: the exponential bound for `ThreeAPFree` subsets
  of `𝔽_qⁿ`.
* `TauCeti.card_le_of_threeAPFree_zmod_three`: the exponential cap set bound in `𝔽₃ⁿ`.

## References

* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_qⁿ` with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343.
* E. Croot, V. F. Lev, and P. P. Pach, *Progression-free sets in `ℤ₄ⁿ` are exponentially small*,
  Ann. of Math. 185 (2017), 331–337.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023.
-/

noncomputable section

public section

open Finset
open scoped Nat

namespace TauCeti

/-! ### Monomial counts -/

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
@[simp]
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

private lemma prod_X_pow_eq_monomial {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin q)
    (g : ι → ℕ) :
    ∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin q) ℕ) ^ g i =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) (g i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma card_filter_count_eq_multinomial {q n : ℕ} {k : Fin q → ℕ}
    (hk : k ∈ piAntidiag (univ : Finset (Fin q)) n) :
    #{e : Fin n → Fin q | (fun j : Fin q => #{i : Fin n | e i = j}) = k} =
      Nat.multinomial univ k := by
  classical
  let c (e : Fin n → Fin q) : Fin q → ℕ := fun j => #{i : Fin n | e i = j}
  have hmul_prod (e : Fin n → Fin q) :
      (∏ i : Fin n, (MvPolynomial.X (e i) : MvPolynomial (Fin q) ℕ)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (c e)) 1 := by
    have h1 := prod_X_pow_eq_monomial (univ : Finset (Fin n)) e (fun _ => 1)
    simp only [pow_one] at h1
    rw [h1]
    refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℕ)) ?_
    ext j
    rw [Finset.sum_apply']
    simp only [c, Finsupp.single_apply, sum_boole, Nat.cast_id]
    simp
  have hpow_lhs : ((∑ j : Fin q, (MvPolynomial.X j : MvPolynomial (Fin q) ℕ)) ^ n) =
      ∑ e : Fin n → Fin q, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (c e)) 1 := by
    have hprod_const : (∑ j : Fin q, (MvPolynomial.X j : MvPolynomial (Fin q) ℕ)) ^ n =
        ∏ _i : Fin n, ∑ j : Fin q, MvPolynomial.X j := by simp
    rw [hprod_const, Fintype.prod_sum]
    exact sum_congr rfl fun e _ => hmul_prod e
  have hpow_rhs : ((∑ j : Fin q, (MvPolynomial.X j : MvPolynomial (Fin q) ℕ)) ^ n) =
      ∑ m ∈ piAntidiag (univ : Finset (Fin q)) n,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) (Nat.multinomial univ m) := by
    rw [sum_pow_eq_sum_piAntidiag univ (fun j => (MvPolynomial.X j : MvPolynomial (Fin q) ℕ)) n]
    refine sum_congr rfl fun m _ => ?_
    have hterm : (∏ j : Fin q, (MvPolynomial.X j : MvPolynomial (Fin q) ℕ) ^ m j) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
      have hsub := prod_X_pow_eq_monomial (univ : Finset (Fin q)) id m
      simp only [id_eq] at hsub
      rw [hsub]
      refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℕ)) ?_
      ext j
      rw [Finset.sum_apply']
      simp [Finsupp.single_apply]
    rw [hterm, ← nsmul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin q) ℕ =>
      p.coeff (Finsupp.equivFunOnFinite.symm k)) (hpow_lhs.symm.trans hpow_rhs)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finsupp.equivFunOnFinite.symm.injective.eq_iff] at hcoeff
  simpa [c, sum_boole, hk] using hcoeff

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
  rw [← card_filter_count_eq_multinomial hk'.1, card_eq_sum_ones]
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

/-! ### The Croot–Lev–Pach lemma -/

section CrootLevPach

private def redDeg (q k : ℕ) : ℕ :=
  if k = 0 then 0 else (k - 1) % (q - 1) + 1

private lemma redDeg_lt {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : redDeg q k < q := by
  unfold redDeg
  split_ifs with hk
  · omega
  · have := Nat.mod_lt (k - 1) (by omega : 0 < q - 1)
    omega

private lemma redDeg_le (q k : ℕ) : redDeg q k ≤ k := by
  unfold redDeg
  split_ifs with hk
  · exact Nat.zero_le k
  · have := Nat.mod_le (k - 1) (q - 1)
    omega

private lemma pow_redDeg {F : Type*} [Field F] [Finite F] (t : F) (k : ℕ) :
    t ^ redDeg (Nat.card F) k = t ^ k := by
  cases nonempty_fintype F
  unfold redDeg
  split_ifs with hk
  · simp [hk]
  · by_cases ht : t = 0
    · simp [ht, hk]
    · have hpow : t ^ (Nat.card F - 1) = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one t ht
      have hk_eq : k = (Nat.card F - 1) * ((k - 1) / (Nat.card F - 1)) +
          ((k - 1) % (Nat.card F - 1) + 1) := by
        have hdm := Nat.div_add_mod (k - 1) (Nat.card F - 1)
        omega
      conv_rhs => rw [hk_eq, pow_add, pow_mul, hpow, one_pow, one_mul]

private lemma sum_prod_pow_fiberwise {F ι : Type*} [Field F] [Finite F] {n : ℕ}
    (hq : 2 ≤ Nat.card F) (S : Finset ι) (M : Finset (Fin n → Fin (Nat.card F)))
    (g : ι → Fin n → ℕ)
    (hg : ∀ e ∈ S, (fun i => ⟨redDeg (Nat.card F) (g e i), redDeg_lt hq (g e i)⟩) ∈ M)
    (x : Fin n → F) (w : ι → F) :
    ∑ e ∈ S, (∏ i, x i ^ g e i) * w e =
      ∑ m ∈ M, (∏ i, x i ^ (m i : ℕ)) *
        ∑ e ∈ S with (fun i => ⟨redDeg (Nat.card F) (g e i), redDeg_lt hq (g e i)⟩) = m,
          w e := by
  let redVec (h : Fin n → ℕ) : Fin n → Fin (Nat.card F) :=
    fun i => ⟨redDeg (Nat.card F) (h i), redDeg_lt hq (h i)⟩
  rw [← sum_fiberwise_of_maps_to (s := S) (g := fun e => redVec (g e)) (t := M) hg]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hm : redVec (g e) = m := (mem_filter.mp he).2
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_redDeg (x i) (g e i)]
  simp [← hm, redVec]

private lemma redVec_mem {q n d : ℕ} (hq : 2 ≤ q) {g : Fin n → ℕ} (hg : ∑ i, g i ≤ d / 2) :
    (fun i => (⟨redDeg q (g i), redDeg_lt hq (g i)⟩ : Fin q)) ∈
      univ.filter fun m : Fin n → Fin q => ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
  have hle : ((∑ i : Fin n, redDeg q (g i) : ℕ) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by
    exact_mod_cast (sum_le_sum fun i _ => redDeg_le _ _).trans hg
  have hdiv : ((d / 2 : ℕ) : ℝ) * 2 ≤ d := by exact_mod_cast Nat.div_mul_le_self d 2
  exact mem_filter.mpr ⟨mem_univ _, hle.trans (by linarith)⟩

private lemma exists_matrix_eval_eq_sum_vecMulVec {F : Type*} [Field F] [Finite F] {n : ℕ}
    (A : Finset (Fin n → F)) (α β : F) (P : MvPolynomial (Fin n) F) {d : ℕ}
    (hP : P.totalDegree ≤ d) :
    let M : Finset (Fin n → Fin (Nat.card F)) :=
      univ.filter fun m => ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2
    ∃ u₁ v₁ u₂ v₂ : (Fin n → Fin (Nat.card F)) → A → F,
      Matrix.of (fun a b : A => MvPolynomial.eval (α • a.val + β • b.val) P) =
        (∑ m ∈ M, Matrix.vecMulVec (u₁ m) (v₁ m)) +
          ∑ m ∈ M, Matrix.vecMulVec (u₂ m) (v₂ m) := by
  classical
  have hq : 2 ≤ Nat.card F := by
    cases nonempty_fintype F; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  let Q := MvPolynomial.eval₂ MvPolynomial.C
    (fun i => MvPolynomial.C α * MvPolynomial.X (Sum.inl i) +
      MvPolynomial.C β * MvPolynomial.X (Sum.inr i)) P
  let S₁ := Q.support.filter fun e => ∑ i : Fin n, e (Sum.inl i) ≤ d / 2
  let S₂ := Q.support.filter fun e => ¬ (∑ i : Fin n, e (Sum.inl i) ≤ d / 2)
  let M : Finset (Fin n → Fin (Nat.card F)) :=
    univ.filter fun m => ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2
  let redVec (g : Fin n → ℕ) : Fin n → Fin (Nat.card F) :=
    fun i => ⟨redDeg (Nat.card F) (g i), redDeg_lt hq (g i)⟩
  refine ⟨fun m a => ∏ i, a.val i ^ (m i : ℕ),
    fun m b => ∑ e ∈ S₁ with redVec (fun i => e (Sum.inl i)) = m,
      Q.coeff e * ∏ i, b.val i ^ e (Sum.inr i),
    fun m a => ∑ e ∈ S₂ with redVec (fun i => e (Sum.inr i)) = m,
      Q.coeff e * ∏ i, a.val i ^ e (Sum.inl i),
    fun m b => ∏ i, b.val i ^ (m i : ℕ), ?_⟩
  ext a b
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    MvPolynomial.eval_smul_add_smul, MvPolynomial.eval_sum_elim]
  rw [← sum_filter_add_sum_filter_not Q.support (fun e => ∑ i : Fin n, e (Sum.inl i) ≤ d / 2)]
  congr 1
  · rw [sum_congr rfl fun _ _ => mul_left_comm (Q.coeff _) _ _]
    exact sum_prod_pow_fiberwise hq S₁ M (fun e i => e (Sum.inl i))
      (fun e he => redVec_mem hq (mem_filter.mp he).2) a.val _
  · have hQdeg : Q.totalDegree ≤ d :=
      ((MvPolynomial.totalDegree_eval₂_C_comp_le P (RingHom.id F) (D := 1) fun i _ =>
        (MvPolynomial.totalDegree_add _ _).trans <| max_le
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C]))
          ((MvPolynomial.totalDegree_mul _ _).trans
            (by simp [MvPolynomial.totalDegree_C]))).trans_eq (mul_one _)).trans hP
    have hS₂ : ∀ e ∈ S₂, redVec (fun i => e (Sum.inr i)) ∈ M := fun e he => by
      simp only [S₂, mem_filter, not_le] at he
      have htot := (MvPolynomial.le_totalDegree he.1).trans hQdeg
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at htot
      exact redVec_mem hq (by omega)
    rw [sum_congr rfl fun _ _ => by rw [mul_comm (∏ i, a.val i ^ _), mul_left_comm],
      sum_prod_pow_fiberwise hq S₂ M (fun e i => e (Sum.inr i)) hS₂ b.val _]
    exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The Croot–Lev–Pach lemma in the form of Ellenberg and Gijswijt: let `α + β + γ = 0`
and let `P` have total degree at most `d`. If `P (α a + β b) = 0` for all distinct `a, b ∈ A`,
then `P (−γ a) ≠ 0` for at most `2 m_{d/2}` elements `a ∈ A`. -/
theorem card_filter_eval_ne_zero_le {F : Type*} [Field F] [Finite F] [DecidableEq F] {n : ℕ}
    (A : Finset (Fin n → F)) {α β γ : F} (hsum : α + β + γ = 0)
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hP : P.totalDegree ≤ d)
    (hvan : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → MvPolynomial.eval (α • a + β • b) P = 0) :
    #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} ≤
      2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := by
  let M : Finset (Fin n → Fin (Nat.card F)) :=
    univ.filter fun m => ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2
  obtain ⟨u₁, v₁, u₂, v₂, hBsum⟩ := exists_matrix_eval_eq_sum_vecMulVec A α β P hP
  let B : Matrix A A F := Matrix.of fun a b => MvPolynomial.eval (α • a.val + β • b.val) P
  have hBdiag : B = Matrix.diagonal (fun a : A => MvPolynomial.eval (-γ • a.val) P) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [B, ← add_smul, eq_neg_of_add_eq_zero_left hsum]
    · simp [B, Matrix.diagonal_apply_ne _ hab, hvan a.val a.prop b.val b.prop
        (Subtype.coe_ne_coe.mpr hab)]
  have hrank : B.rank ≤ 2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := by
    dsimp only [B]
    rw [hBsum]
    calc ((∑ m ∈ M, Matrix.vecMulVec (u₁ m) (v₁ m)) +
            ∑ m ∈ M, Matrix.vecMulVec (u₂ m) (v₂ m)).rank
        ≤ (∑ m ∈ M, Matrix.vecMulVec (u₁ m) (v₁ m)).rank +
            (∑ m ∈ M, Matrix.vecMulVec (u₂ m) (v₂ m)).rank := Matrix.rank_add_le _ _
      _ ≤ #M + #M := Nat.add_le_add
          (Matrix.rank_sum_vecMulVec_le M u₁ v₁) (Matrix.rank_sum_vecMulVec_le M u₂ v₂)
      _ = 2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := by
          rw [two_mul, monomialCount_def]
  rw [hBdiag, Matrix.rank_diagonal] at hrank
  have hcard : #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} =
      Fintype.card {a : A // MvPolynomial.eval (-γ • a.val) P ≠ 0} := by
    rw [Fintype.card_subtype]
    refine card_bij (fun a ha => (⟨a, (mem_filter.mp ha).1⟩ : A))
      (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
      (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
      fun b hb => ⟨b.val, mem_filter.mpr ⟨b.prop, by simpa using (mem_filter.mp hb).2⟩, rfl⟩
  exact hcard ▸ hrank

end CrootLevPach

/-! ### The Ellenberg–Gijswijt theorem -/

section EllenbergGijswijt

private lemma finrank_restrictDegree_inf_restrictTotalDegree_eq_monomialCount
    {F : Type*} [Field F] [Finite F] {n d : ℕ} :
    Module.finrank F
      (↥(MvPolynomial.restrictDegree (Fin n) F (Nat.card F - 1) ⊓
          MvPolynomial.restrictTotalDegree (Fin n) F d)) =
      monomialCount (Nat.card F) n d := by
  classical
  have hq : 0 < Nat.card F := Nat.card_pos
  rw [TauCeti.finrank_restrictDegree_inf_restrictTotalDegree, monomialCount_def,
    ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ?_
  exact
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

private lemma exists_poly_vanish_outside_image {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {n : ℕ} (A : Finset (Fin n → F)) {γ : F} (hγ : γ ≠ 0) (d : ℕ) :
    ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
      (∀ x ∉ A.image (fun a => -γ • a), MvPolynomial.eval x P = 0) ∧
      monomialCount (Nat.card F) n d - (Nat.card F ^ n - #A) ≤
        #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} := by
  classical
  cases nonempty_fintype F
  let q := Nat.card F
  let W := MvPolynomial.restrictDegree (Fin n) F (q - 1) ⊓
    MvPolynomial.restrictTotalDegree (Fin n) F d
  let Scomp : Finset (Fin n → F) := univ \ A.image (fun a => -γ • a)
  have hcomp_card : #Scomp = q ^ n - #A := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, card_image_of_injective A
      (smul_right_injective (Fin n → F) (neg_ne_zero.mpr hγ))]
  let ψ : W →ₗ[F] (Scomp → F) :=
    { toFun := fun P x => MvPolynomial.eval x.val P.val
      map_add' := fun P₁ P₂ => by ext x; simp
      map_smul' := fun c P => by ext x; simp }
  have hker_dim : monomialCount q n d - (q ^ n - #A) ≤ Module.finrank F (LinearMap.ker ψ) := by
    have hsum_dim := ψ.finrank_range_add_finrank_ker
    have hW : Module.finrank F W = monomialCount q n d :=
      finrank_restrictDegree_inf_restrictTotalDegree_eq_monomialCount
    have hrng : Module.finrank F (LinearMap.range ψ) ≤ q ^ n - #A :=
      (Submodule.finrank_le _).trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcomp_card])
    omega
  let evalW : W →ₗ[F] ((Fin n → F) → F) :=
    ((MvPolynomial.evalₗ F (Fin n)).comp
      (MvPolynomial.restrictDegree (Fin n) F (q - 1)).subtype).comp
      (Submodule.inclusion inf_le_left)
  have hevalW_inj : Function.Injective evalW := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, MvPolynomial.ker_evalₗ_restrictDegree,
      Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact Submodule.inclusion_injective _
  obtain ⟨f, hfU, hfsupp⟩ :=
    Submodule.exists_finrank_le_card_filter_ne_zero ((LinearMap.ker ψ).map evalW)
  obtain ⟨P, hPker, rfl⟩ := Submodule.mem_map.mp hfU
  have hvan_out : ∀ x ∉ A.image (-γ • ·), MvPolynomial.eval x P.val = 0 := fun x hx =>
    congr_fun (LinearMap.mem_ker.mp hPker) ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
  have hcard_eq : #{x : Fin n → F | evalW P x ≠ 0} ≤
      #{a ∈ A | MvPolynomial.eval (-γ • a) P.val ≠ 0} := by
    refine (card_le_card (t := (A.filter fun a => MvPolynomial.eval (-γ • a) P.val ≠ 0).image
      (-γ • ·)) fun x hx => ?_).trans card_image_le
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (by_contra fun h => (mem_filter.mp hx).2 (hvan_out x h))
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, (mem_filter.mp hx).2⟩, rfl⟩
  have hU_dim := (Submodule.equivMapOfInjective evalW hevalW_inj (LinearMap.ker ψ)).finrank_eq
  exact ⟨P.val, (MvPolynomial.mem_restrictTotalDegree (σ := Fin n) (m := d) P.val).mp P.prop.2,
    hvan_out, hker_dim.trans (hU_dim.symm ▸ hfsupp.trans hcard_eq)⟩

/-- The Ellenberg–Gijswijt theorem: let `α + β + γ = 0`. If the only solutions of
`α a₁ + β a₂ + γ a₃ = 0` in `A³` have `a₁ = a₂ = a₃`, then `|A| ≤ 3 m_{(q - 1) n / 3}`. -/
theorem card_le_three_mul_monomialCount {F : Type*} [Field F] [Finite F] {n : ℕ}
    (A : Finset (Fin n → F)) {α β γ : F} (hsum : α + β + γ = 0)
    (hA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, α • a₁ + β • a₂ + γ • a₃ = 0 → a₁ = a₂ ∧ a₂ = a₃) :
    #A ≤ 3 * monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) := by
  classical
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  have hq_real : (1 : ℝ) ≤ Nat.card F := by exact_mod_cast hq
  by_cases hγ : γ = 0
  · have hsub : (A : Set (Fin n → F)).Subsingleton := fun a ha b hb => by
      have hαβ : α + β = 0 := by linear_combination hsum - hγ
      have h0 : α • b + β • b + γ • a = 0 := by
        rw [← add_smul, hαβ, zero_smul, hγ, zero_smul, add_zero]
      exact (hA b hb b hb a ha h0).2.symm
    have hA1 : #A ≤ 1 := Finset.card_le_one.mpr hsub
    have hm1 : 1 ≤ monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) :=
      (monomialCount_zero_degree hq).symm.trans_le (monomialCount_mono (by positivity))
    omega
  · let D : ℝ := 2 * ((Nat.card F : ℝ) - 1) * n / 3
    let d : ℕ := Nat.floor D
    have hD0 : 0 ≤ D := by dsimp only [D]; positivity
    obtain ⟨P, hPdeg, hvan_out, hlow⟩ := exists_poly_vanish_outside_image A hγ d
    have hvan : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → MvPolynomial.eval (α • a + β • b) P = 0 := by
      intro a ha b hb hab
      refine hvan_out _ ?_
      rw [mem_image]
      rintro ⟨c, hc, hceq⟩
      exact hab (hA a ha b hb c hc (by rw [← hceq, neg_smul, neg_add_cancel])).1
    have hhigh := card_filter_eval_ne_zero_le A hsum P hPdeg hvan
    have hAq : #A ≤ Nat.card F ^ n := by
      cases nonempty_fintype F
      simpa [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card] using card_le_univ A
    have hmq : monomialCount (Nat.card F) n d ≤ Nat.card F ^ n := monomialCount_le_pow _ n d
    have hm1 : monomialCount (Nat.card F) n ((d : ℝ) / 2) ≤
        monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) :=
      monomialCount_mono (by have := Nat.floor_le hD0; dsimp only [D] at this; linarith)
    have hm2 : Nat.card F ^ n - monomialCount (Nat.card F) n d ≤
        monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) := by
      rw [monomialCount_floor_eq hD0]
      exact (pow_sub_monomialCount_le _ n D).trans
        (monomialCount_mono (by dsimp only [D]; linarith))
    omega

/-- The bound for sets without three-term progressions over every finite field, the case
`α = β = 1`, `γ = -2` of `card_le_three_mul_monomialCount`: such a subset of `𝔽_qⁿ` has at most
`3 m_{(q - 1) n / 3}` elements. -/
theorem card_le_of_threeAPFree {F : Type*} [Field F] [Finite F] {n : ℕ}
    (A : Finset (Fin n → F)) (hA : ThreeAPFree (A : Set (Fin n → F))) :
    #A ≤ 3 * monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) := by
  refine card_le_three_mul_monomialCount A (α := 1) (β := 1) (γ := -2) (by ring) ?_
  intro a₁ ha₁ a₂ ha₂ a₃ ha₃ h0
  have h12 : a₁ + a₂ = a₃ + a₃ := by
    have h2 : (-2 : F) • a₃ = -(a₃ + a₃) := by
      rw [neg_smul, ← one_add_one_eq_two, add_smul, one_smul]
    rw [one_smul, one_smul, h2, ← sub_eq_add_neg] at h0
    exact eq_of_sub_eq_zero h0
  have h13 : a₁ = a₃ := hA ha₁ ha₃ ha₂ h12
  have h23 : a₂ = a₃ := add_left_cancel (h13 ▸ h12)
  exact ⟨h13.trans h23.symm, h23⟩

end EllenbergGijswijt

/-! ### Exponential cap set bounds -/

private lemma monomialCount_mul_rpow_le (q n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) * x ^ (((q : ℝ) - 1) * n / 3) ≤
      (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by
  let D : ℝ := ((q : ℝ) - 1) * n / 3
  have hterm (e : Fin n → Fin q) (he : ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D) :
      x ^ D ≤ ∏ i : Fin n, x ^ (e i : ℕ) := by
    calc x ^ D ≤ x ^ ((∑ i, (e i : ℕ) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx hx1 he
      _ = x ^ (∑ i, (e i : ℕ)) := Real.rpow_natCast x _
      _ = ∏ i : Fin n, x ^ (e i : ℕ) := (prod_pow_eq_pow_sum _ _ _).symm
  calc (monomialCount q n D : ℝ) * x ^ D
      = ∑ _e ∈ univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D),
          x ^ D := by simp [monomialCount_def]
    _ ≤ ∑ e ∈ univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D),
          ∏ i : Fin n, x ^ (e i : ℕ) := sum_le_sum fun e he => hterm e (mem_filter.mp he).2
    _ ≤ ∑ e : Fin n → Fin q, ∏ i : Fin n, x ^ (e i : ℕ) :=
        sum_le_univ_sum_of_nonneg fun e => prod_nonneg fun _ _ => pow_nonneg hx.le _
    _ = ∏ _i : Fin n, ∑ j : Fin q, x ^ (j : ℕ) :=
        (Fintype.prod_sum (fun (_ : Fin n) (j : Fin q) => x ^ (j : ℕ))).symm
    _ = (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by simp

private lemma natCast_mul_rpow_le_sum_pow {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 < x) :
    (q : ℝ) * x ^ (((q : ℝ) - 1) / 2) ≤ ∑ j : Fin q, x ^ (j : ℕ) := by
  let f : Fin q → Fin q := fun j => ⟨q - 1 - j, by omega⟩
  have hf : Function.Bijective f := (Function.Involutive.bijective fun j => by
    ext; simp [f]; omega)
  have hpair (j : Fin q) :
      2 * x ^ (((q : ℝ) - 1) / 2) ≤ x ^ (j : ℕ) + x ^ (f j : ℕ) := by
    have hsq := sq_nonneg (x ^ ((j : ℝ) / 2) - x ^ ((f j : ℝ) / 2))
    have hmul : x ^ ((j : ℝ) / 2) * x ^ ((f j : ℝ) / 2) = x ^ (((q : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hx]
      congr 1
      have hsum : (j : ℕ) + (f j : ℕ) = q - 1 := by simp [f]; omega
      have hcast : (j : ℝ) + (f j : ℝ) = (q : ℝ) - 1 := by
        rw [← Nat.cast_add, hsum, Nat.cast_sub hq, Nat.cast_one]
      linarith
    have hsq1 : (x ^ ((j : ℝ) / 2)) ^ 2 = x ^ (j : ℕ) := by
      rw [← Real.rpow_natCast (x ^ ((j : ℝ) / 2)) 2, ← Real.rpow_mul hx.le]
      simp [Real.rpow_natCast]
    have hsq2 : (x ^ ((f j : ℝ) / 2)) ^ 2 = x ^ (f j : ℕ) := by
      rw [← Real.rpow_natCast (x ^ ((f j : ℝ) / 2)) 2, ← Real.rpow_mul hx.le]
      simp [Real.rpow_natCast]
    linarith
  have h2sum : 2 * ((q : ℝ) * x ^ (((q : ℝ) - 1) / 2)) ≤ 2 * ∑ j : Fin q, x ^ (j : ℕ) := by
    calc 2 * ((q : ℝ) * x ^ (((q : ℝ) - 1) / 2))
        = ∑ _j : Fin q, 2 * x ^ (((q : ℝ) - 1) / 2) := by simp; ring
      _ ≤ ∑ j : Fin q, (x ^ (j : ℕ) + x ^ (f j : ℕ)) := sum_le_sum fun j _ => hpair j
      _ = ∑ j : Fin q, x ^ (j : ℕ) + ∑ j : Fin q, x ^ (f j : ℕ) := sum_add_distrib
      _ = 2 * ∑ j : Fin q, x ^ (j : ℕ) := by
          rw [Fintype.sum_bijective f hf (fun j => x ^ (f j : ℕ)) (fun j => x ^ (j : ℕ))
            (fun _ => rfl), two_mul]
  linarith

/-- Exponential bound for sets without three-term progressions over an arbitrary finite field `F`
of cardinality `q`: for every `x > 0`, `|A| ≤ 3 (∑ j < q, x^j)ⁿ / x^((q - 1)n / 3)`. -/
theorem card_le_of_threeAPFree_sum_pow_div {F : Type*} [Field F] [Finite F] {n : ℕ}
    (A : Finset (Fin n → F)) (hA : ThreeAPFree (A : Set (Fin n → F))) {x : ℝ} (hx : 0 < x) :
    (#A : ℝ) ≤ 3 * (∑ j : Fin (Nat.card F), x ^ (j : ℕ)) ^ n /
      x ^ (((Nat.card F : ℝ) - 1) * n / 3) := by
  let q := Nat.card F
  have hpos : 0 < x ^ (((q : ℝ) - 1) * n / 3) := Real.rpow_pos_of_pos hx _
  rw [le_div_iff₀ hpos]
  by_cases hx1 : x ≤ 1
  · have hEG : (#A : ℝ) ≤ 3 * (monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) := by
      exact_mod_cast card_le_of_threeAPFree A hA
    calc (#A : ℝ) * x ^ (((q : ℝ) - 1) * n / 3)
        ≤ 3 * (monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) *
            x ^ (((q : ℝ) - 1) * n / 3) := mul_le_mul_of_nonneg_right hEG hpos.le
      _ = 3 * ((monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) *
            x ^ (((q : ℝ) - 1) * n / 3)) := by ring
      _ ≤ 3 * (∑ j : Fin q, x ^ (j : ℕ)) ^ n :=
          mul_le_mul_of_nonneg_left (monomialCount_mul_rpow_le q n hx hx1) (by norm_num)
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hq : 1 ≤ q := Nat.card_pos
    have hAq : (#A : ℝ) ≤ (q : ℝ) ^ n := by
      cases nonempty_fintype F
      have hcard : #A ≤ q ^ n := by
        simpa [q, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card] using
          card_le_univ A
      exact_mod_cast hcard
    have hrpow : x ^ (((q : ℝ) - 1) / 3) ≤ x ^ (((q : ℝ) - 1) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le hx1' ?_
      have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hq)
      linarith
    have hbase : (q : ℝ) * x ^ (((q : ℝ) - 1) / 3) ≤ ∑ j : Fin q, x ^ (j : ℕ) :=
      (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg q)).trans
        (natCast_mul_rpow_le_sum_pow hq hx)
    have hpow : (q : ℝ) ^ n * x ^ (((q : ℝ) - 1) * n / 3) ≤
        (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by
      have hexp : x ^ (((q : ℝ) - 1) * n / 3) = (x ^ (((q : ℝ) - 1) / 3)) ^ n := by
        rw [← Real.rpow_natCast (x ^ (((q : ℝ) - 1) / 3)) n, ← Real.rpow_mul hx.le]
        congr 1; ring
      rw [hexp, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase n
    have hsum_nonneg : 0 ≤ (∑ j : Fin q, x ^ (j : ℕ)) ^ n :=
      pow_nonneg (sum_nonneg fun _ _ => pow_nonneg hx.le _) n
    calc (#A : ℝ) * x ^ (((q : ℝ) - 1) * n / 3) ≤ (q : ℝ) ^ n * x ^ (((q : ℝ) - 1) * n / 3) :=
          mul_le_mul_of_nonneg_right hAq hpos.le
      _ ≤ (∑ j : Fin q, x ^ (j : ℕ)) ^ n := hpow
      _ ≤ 3 * (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by linarith

/-- The exponential cap set bound in `𝔽₃ⁿ`: for every `x > 0`, a subset `A` free of nontrivial
three-term progressions satisfies `|A| ≤ 3 (1 + x + x²)ⁿ / x^(2n/3)`. -/
theorem card_le_of_threeAPFree_zmod_three {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) {x : ℝ} (hx : 0 < x) :
    (#A : ℝ) ≤ 3 * (1 + x + x ^ 2) ^ n / x ^ ((2 * n : ℝ) / 3) := by
  have h := card_le_of_threeAPFree_sum_pow_div A hA hx
  have hsum : (∑ j : Fin (Nat.card (ZMod 3)), x ^ (j : ℕ)) = 1 + x + x ^ 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card 3, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have hexp : ((Nat.card (ZMod 3) : ℝ) - 1) * n / 3 = (2 * n : ℝ) / 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card 3]
    push_cast
    ring
  rwa [hsum, hexp] at h

end TauCeti
