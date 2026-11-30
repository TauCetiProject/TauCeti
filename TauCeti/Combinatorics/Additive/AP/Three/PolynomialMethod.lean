/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The polynomial method for three-term progressions and cap sets

This file proves the Croot–Lev–Pach lemma in the form of Ellenberg and Gijswijt, the
Ellenberg–Gijswijt theorem over arbitrary finite fields, the resulting bound for `ThreeAPFree`
sets in `𝔽_qⁿ`, and the explicit exponential bound in `𝔽₃ⁿ`.

## Main definitions

* `TauCeti.monomialCount`: the number `m(q, n, d)` of exponent vectors `e : Fin n → Fin q` with
  total degree at most `d`.

## Main results

* `TauCeti.card_filter_eval_ne_zero_le`: the Croot–Lev–Pach lemma in the form of Ellenberg and
  Gijswijt.
* `TauCeti.card_le_three_mul_monomialCount`: the Ellenberg–Gijswijt theorem.
* `TauCeti.card_le_of_threeAPFree`: the monomial-count bound for `ThreeAPFree` subsets of `𝔽_qⁿ`.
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

namespace TauCeti

/-! ### Monomial counts -/

/-- The number `m_d` of monomials in `n` variables in which each variable has degree at most
`q - 1` and whose total degree is at most the real number `d`: the exponent vectors
`e : Fin n → Fin q` with `∑ i, e i ≤ d`. -/
def monomialCount (q n : ℕ) (d : ℝ) : ℕ :=
  #{e : Fin n → Fin q | ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d}

/-- `monomialCount` is monotone in the degree bound `d`. -/
theorem monomialCount_mono {q n : ℕ} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    monomialCount q n d₁ ≤ monomialCount q n d₂ := by
  refine card_le_card fun e he => ?_
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  exact he.trans hd

/-- `monomialCount q n d` is at most `q ^ n`. -/
theorem monomialCount_le_pow (q n : ℕ) (d : ℝ) : monomialCount q n d ≤ q ^ n := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For a nonnegative real degree bound `d`, `monomialCount` does not change when `d` is replaced
by `⌊d⌋₊`. -/
theorem monomialCount_floor_eq {q n : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    monomialCount q n (Nat.floor d) = monomialCount q n d := by
  simp only [monomialCount]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, Nat.cast_le, Nat.le_floor_iff hd]

/-- Complement bound for `monomialCount`: `q ^ n - m(q, n, d) ≤ m(q, n, (q - 1)n - d)`. -/
theorem pow_sub_monomialCount_le (q n : ℕ) (d : ℝ) :
    q ^ n - monomialCount q n d ≤ monomialCount q n (((q : ℝ) - 1) * n - d) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases eq_or_ne n 0 with rfl | hn0
    · by_cases hd : 0 ≤ d
      · simp [monomialCount, hd]
      · simp [monomialCount, hd, le_of_not_ge hd]
    · simp [zero_pow hn0]
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  let f : (Fin n → Fin q) → (Fin n → Fin q) := fun e i => ⟨q - 1 - e i, by omega⟩
  have hf : Function.Involutive f := fun e => by ext i; simp [f]; omega
  have hle (e : Fin n → Fin q) : ∑ i : Fin n, (e i : ℕ) ≤ (q - 1) * n := by
    calc ∑ i : Fin n, (e i : ℕ) ≤ ∑ _i : Fin n, (q - 1) := sum_le_sum fun i _ => by omega
      _ = (q - 1) * n := by simp [mul_comm]
  have hsum (e : Fin n → Fin q) :
      ∑ i : Fin n, (f e i : ℕ) = (q - 1) * n - ∑ i : Fin n, (e i : ℕ) := by
    have hadd : ∑ i : Fin n, (f e i : ℕ) + ∑ i : Fin n, (e i : ℕ) = (q - 1) * n := by
      rw [← sum_add_distrib]
      calc ∑ i : Fin n, ((f e i : ℕ) + (e i : ℕ)) = ∑ _i : Fin n, (q - 1) :=
            sum_congr rfl fun i _ => by simp [f]; omega
        _ = (q - 1) * n := by simp [mul_comm]
    omega
  have hsub : q ^ n - monomialCount q n d =
      #{e : Fin n → Fin q | ¬ (((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ d)} := by
    rw [monomialCount, show q ^ n = #(univ : Finset (Fin n → Fin q)) by simp [Fintype.card_fin],
      ← card_sdiff_of_subset (subset_univ _), sdiff_eq_filter]
    simp
  rw [hsub, monomialCount]
  refine card_le_card_of_injOn f (fun e he => ?_) hf.injective.injOn
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_le] at he ⊢
  rw [hsum, Nat.cast_sub (hle e), Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
  linarith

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

private lemma rank_sum_vecMulVec_le {F m ι : Type*} [Field F] [Finite m]
    (s : Finset ι) (u v : ι → m → F) :
    (∑ i ∈ s, Matrix.vecMulVec (u i) (v i)).rank ≤ #s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, add_comm #s 1]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) ih)

private lemma totalDegree_eval₂_linear_le {F : Type*} [Field F] {n : ℕ} (α β : F)
    (P : MvPolynomial (Fin n) F) :
    (MvPolynomial.eval₂ MvPolynomial.C
      (fun i => MvPolynomial.C α * MvPolynomial.X (Sum.inl i) +
        MvPolynomial.C β * MvPolynomial.X (Sum.inr i)) P).totalDegree ≤ P.totalDegree := by
  let f : Fin n → MvPolynomial (Fin n ⊕ Fin n) F := fun i =>
    MvPolynomial.C α * MvPolynomial.X (Sum.inl i) + MvPolynomial.C β * MvPolynomial.X (Sum.inr i)
  have hf (i : Fin n) : (f i).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval₂_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.eval₂_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (f i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * (f i).totalDegree :=
        sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i :=
        sum_le_sum fun i _ => by simpa using Nat.mul_le_mul_left (s i) (hf i)
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

private lemma sum_elim_eval_eq {F : Type*} [Field F] {n : ℕ} (α β : F)
    (P : MvPolynomial (Fin n) F) (a b : Fin n → F) :
    MvPolynomial.eval (Sum.elim a b) (MvPolynomial.eval₂ MvPolynomial.C
      (fun i => MvPolynomial.C α * MvPolynomial.X (Sum.inl i) +
        MvPolynomial.C β * MvPolynomial.X (Sum.inr i)) P) =
      MvPolynomial.eval (α • a + β • b) P := by
  rw [← MvPolynomial.eval_assoc]
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun i => by simp)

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

private lemma eval_linear_as_sum {F : Type*} [Field F] {n : ℕ}
    (α β : F) (P : MvPolynomial (Fin n) F) (a b : Fin n → F) :
    let Q := MvPolynomial.eval₂ MvPolynomial.C
      (fun i => MvPolynomial.C α * MvPolynomial.X (Sum.inl i) +
        MvPolynomial.C β * MvPolynomial.X (Sum.inr i)) P
    MvPolynomial.eval (α • a + β • b) P =
      ∑ e ∈ Q.support, Q.coeff e *
        ((∏ i, a i ^ e (Sum.inl i)) * ∏ i, b i ^ e (Sum.inr i)) := by
  intro Q
  rw [← sum_elim_eval_eq α β P a b]
  change MvPolynomial.eval (Sum.elim a b) Q = _
  conv_lhs => rw [Q.as_sum, MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

private lemma redVec_mem {q n d : ℕ} (hq : 2 ≤ q) {g : Fin n → ℕ} (hg : ∑ i, g i ≤ d / 2) :
    (fun i => (⟨redDeg q (g i), redDeg_lt hq (g i)⟩ : Fin q)) ∈
      univ.filter fun m : Fin n → Fin q => ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
  have hle : ((∑ i : Fin n, redDeg q (g i) : ℕ) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by
    exact_mod_cast (sum_le_sum fun i _ => redDeg_le _ _).trans hg
  have hdiv : ((d / 2 : ℕ) : ℝ) * 2 ≤ d := by exact_mod_cast Nat.div_mul_le_self d 2
  exact mem_filter.mpr ⟨mem_univ _, hle.trans (by linarith)⟩

private lemma matrix_eval_eq_sum_vecMulVec {F : Type*} [Field F] [Finite F] {n : ℕ}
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
    eval_linear_as_sum]
  rw [← sum_filter_add_sum_filter_not Q.support (fun e => ∑ i : Fin n, e (Sum.inl i) ≤ d / 2)]
  congr 1
  · calc ∑ e ∈ S₁, Q.coeff e * ((∏ i, a.val i ^ e (Sum.inl i)) * ∏ i, b.val i ^ e (Sum.inr i))
        = ∑ e ∈ S₁, (∏ i, a.val i ^ e (Sum.inl i)) *
            (Q.coeff e * ∏ i, b.val i ^ e (Sum.inr i)) := sum_congr rfl fun _ _ => by ring
      _ = _ := sum_prod_pow_fiberwise hq S₁ M (fun e i => e (Sum.inl i))
            (fun e he => redVec_mem hq (mem_filter.mp he).2) a.val _
  · have hS₂ : ∀ e ∈ S₂, redVec (fun i => e (Sum.inr i)) ∈ M := fun e he => by
      simp only [S₂, mem_filter, not_le] at he
      have htot : ∑ i : Fin n, e (Sum.inl i) + ∑ i : Fin n, e (Sum.inr i) ≤ d := by
        have := (MvPolynomial.le_totalDegree he.1).trans
          ((totalDegree_eval₂_linear_le α β P).trans hP)
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at this
      exact redVec_mem hq (by omega)
    calc ∑ e ∈ S₂, Q.coeff e * ((∏ i, a.val i ^ e (Sum.inl i)) * ∏ i, b.val i ^ e (Sum.inr i))
        = ∑ e ∈ S₂, (∏ i, b.val i ^ e (Sum.inr i)) *
            (Q.coeff e * ∏ i, a.val i ^ e (Sum.inl i)) := sum_congr rfl fun _ _ => by ring
      _ = ∑ m ∈ M, (∏ i, b.val i ^ (m i : ℕ)) * _ :=
            sum_prod_pow_fiberwise hq S₂ M (fun e i => e (Sum.inr i)) hS₂ b.val _
      _ = _ := sum_congr rfl fun _ _ => mul_comm _ _

/-- 3.2 The Croot–Lev–Pach lemma in the form of Ellenberg and Gijswijt: let `α + β + γ = 0`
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
  obtain ⟨u₁, v₁, u₂, v₂, hBsum⟩ := matrix_eval_eq_sum_vecMulVec A α β P hP
  let B : Matrix A A F := Matrix.of fun a b => MvPolynomial.eval (α • a.val + β • b.val) P
  have hBdiag : B = Matrix.diagonal (fun a : A => MvPolynomial.eval (-γ • a.val) P) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [B, ← add_smul, eq_neg_of_add_eq_zero_left hsum]
    · simp [B, Matrix.diagonal_apply_ne _ hab, hvan a.val a.prop b.val b.prop
        (Subtype.coe_ne_coe.mpr hab)]
  have hrank : B.rank ≤ 2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := by
    rw [show B = _ from hBsum]
    calc ((∑ m ∈ M, Matrix.vecMulVec (u₁ m) (v₁ m)) +
            ∑ m ∈ M, Matrix.vecMulVec (u₂ m) (v₂ m)).rank
        ≤ (∑ m ∈ M, Matrix.vecMulVec (u₁ m) (v₁ m)).rank +
            (∑ m ∈ M, Matrix.vecMulVec (u₂ m) (v₂ m)).rank := Matrix.rank_add_le _ _
      _ ≤ #M + #M := Nat.add_le_add (rank_sum_vecMulVec_le M u₁ v₁) (rank_sum_vecMulVec_le M u₂ v₂)
      _ = 2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := by rw [two_mul]; rfl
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

private lemma ker_evalₗ_restrictDegree {F : Type*} [Field F] [Finite F] {n : ℕ} :
    LinearMap.ker ((MvPolynomial.evalₗ F (Fin n)).comp
      (MvPolynomial.restrictDegree (Fin n) F (Nat.card F - 1)).subtype) = ⊥ := by
  classical
  cases nonempty_fintype F
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  let R' := MvPolynomial.restrictDegree (Fin n) F (Nat.card F - 1)
  have hrange : LinearMap.range ((MvPolynomial.evalₗ F (Fin n)).comp R'.subtype) = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    simpa [R', hq] using MvPolynomial.map_restrict_dom_evalₗ F (Fin n)
  have hfin : Module.finrank F R' = Module.finrank F ((Fin n → F) → F) := by
    let S : Set (Fin n →₀ ℕ) := {s | ∀ i, s i ≤ Nat.card F - 1}
    have hSfin : S.Finite :=
      ((Set.Finite.pi' fun _ => Set.finite_le_nat (Nat.card F - 1)).preimage
        DFunLike.coe_injective.injOn).subset fun _ hs i => hs i
    let := hSfin.fintype
    have heq : R' = MvPolynomial.restrictSupport F S := rfl
    rw [heq, Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport F S),
      Module.finrank_fintype_fun_eq_card]
    have hcard_pos : 0 < Fintype.card F := Fintype.card_pos
    refine Fintype.card_congr ?_
    refine (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun s => ?_).trans
      ((Equiv.subtypePiEquivPi (p := fun (_ : Fin n) (k : ℕ) => k ≤ Fintype.card F - 1)).trans
        (Equiv.arrowCongr (Equiv.refl _)
          ((Equiv.subtypeEquivRight fun k => by omega).trans
            (Fin.equivSubtype.symm.trans (Fintype.equivFin F).symm))))
    simp [S]
  exact (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfin).mpr hrange

private lemma exists_finrank_le_card_filter_ne_zero {F X : Type*} [Field F] [Finite F]
    [Fintype X] [DecidableEq F] (U : Submodule F (X → F)) :
    ∃ f ∈ U, Module.finrank F U ≤ #{x : X | f x ≠ 0} := by
  classical
  have : Finite U := Subtype.finite
  let : Fintype U := Fintype.ofFinite U
  obtain ⟨⟨f, hfU⟩, _, hmax⟩ := Finset.exists_max_image (univ : Finset U)
    (fun g => #{x : X | g.val x ≠ 0}) ⟨0, mem_univ _⟩
  refine ⟨f, hfU, ?_⟩
  by_contra! hlt
  let S : Finset X := univ.filter fun x => f x ≠ 0
  let res : U →ₗ[F] (S → F) :=
    { toFun := fun g x => g.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_pos : 0 < Module.finrank F (LinearMap.ker res) := by
    have hsum := res.finrank_range_add_finrank_ker
    have hrng : Module.finrank F (LinearMap.range res) ≤ #S :=
      (Submodule.finrank_le _).trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    change #S < Module.finrank F U at hlt
    omega
  obtain ⟨⟨g, hgU⟩, hgk, hgne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.nontrivial_iff_ne_bot.mp
      (Module.finrank_pos_iff (M := LinearMap.ker res).mp hker_pos))
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp fun h => hgne (Subtype.ext h)
  have hgres : ∀ x ∈ S, g x = 0 := fun x hx => congr_fun (LinearMap.mem_ker.mp hgk) ⟨x, hx⟩
  have hx₀_not : x₀ ∉ S := fun h => hx₀ (hgres x₀ h)
  have hsub : S ⊂ univ.filter fun x => (f + g) x ≠ 0 := by
    rw [ssubset_iff_of_subset]
    · refine ⟨x₀, mem_filter.mpr ⟨mem_univ _, ?_⟩, hx₀_not⟩
      have hf0 : f x₀ = 0 := by simpa [S] using hx₀_not
      simpa [hf0] using hx₀
    · intro x hx
      have hfx : f x ≠ 0 := (mem_filter.mp hx).2
      simp only [mem_filter, mem_univ, true_and]
      simpa [hgres x hx] using hfx
  exact (card_lt_card hsub).not_ge (hmax ⟨f + g, U.add_mem hfU hgU⟩ (mem_univ _))

private lemma finrank_restrictDegree_inf_restrictTotalDegree {F : Type*} [Field F] [Finite F]
    {n d : ℕ} :
    Module.finrank F
      (↥(MvPolynomial.restrictDegree (Fin n) F (Nat.card F - 1) ⊓
          MvPolynomial.restrictTotalDegree (Fin n) F d)) =
      monomialCount (Nat.card F) n d := by
  classical
  have hq : 0 < Nat.card F := Nat.card_pos
  let S : Set (Fin n →₀ ℕ) :=
    {s | (∀ i, s i ≤ Nat.card F - 1) ∧ s.sum (fun _ e => e) ≤ d}
  have heq : MvPolynomial.restrictDegree (Fin n) F (Nat.card F - 1) ⊓
      MvPolynomial.restrictTotalDegree (Fin n) F d = MvPolynomial.restrictSupport F S := by
    ext p
    simp [Submodule.mem_inf, MvPolynomial.mem_restrictDegree,
      MvPolynomial.mem_restrictTotalDegree, MvPolynomial.mem_restrictSupport_iff,
      MvPolynomial.totalDegree, Finset.sup_le_iff, S, Set.subset_def]
    aesop
  have hSfin : S.Finite :=
    ((Set.Finite.pi' fun _ => Set.finite_le_nat (Nat.card F - 1)).preimage
      DFunLike.coe_injective.injOn).subset fun _ hs i => hs.1 i
  let := hSfin.fintype
  rw [heq, Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport F S),
    Fintype.card_of_subtype hSfin.toFinset (fun s => by simp), monomialCount]
  refine card_bij
    (fun s _ i => ⟨s i, by have := (hSfin.mem_toFinset.mp (by assumption)).1 i; omega⟩)
    (fun s hs => ?_) (fun s₁ _ s₂ _ h => by ext i; exact congr_arg Fin.val (congr_fun h i))
    fun e he => ⟨Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)), ?_, by ext i; simp⟩
  · simp only [Set.Finite.mem_toFinset, S, Set.mem_ofPred_eq] at hs
    simp only [mem_filter, mem_univ, true_and]
    rw [← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
    exact_mod_cast hs.2
  · simp only [Set.Finite.mem_toFinset, S, Set.mem_ofPred_eq]
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨fun i => by simp; omega, ?_⟩
    rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl)]
    simpa using (Nat.cast_le (α := ℝ)).mp he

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
      finrank_restrictDegree_inf_restrictTotalDegree
    have hrng : Module.finrank F (LinearMap.range ψ) ≤ q ^ n - #A :=
      (Submodule.finrank_le _).trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcomp_card])
    omega
  let evalW : W →ₗ[F] ((Fin n → F) → F) :=
    ((MvPolynomial.evalₗ F (Fin n)).comp
      (MvPolynomial.restrictDegree (Fin n) F (q - 1)).subtype).comp
      (Submodule.inclusion inf_le_left)
  have hevalW_inj : Function.Injective evalW := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ker_evalₗ_restrictDegree, Submodule.comap_bot,
      LinearMap.ker_eq_bot]
    exact Submodule.inclusion_injective _
  obtain ⟨f, hfU, hfsupp⟩ := exists_finrank_le_card_filter_ne_zero ((LinearMap.ker ψ).map evalW)
  obtain ⟨P, hPker, rfl⟩ := Submodule.mem_map.mp hfU
  have hvan_out : ∀ x ∉ A.image (fun a => -γ • a), MvPolynomial.eval x P.val = 0 := fun x hx =>
    congr_fun (LinearMap.mem_ker.mp hPker) ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
  have hcard_eq : #{x : Fin n → F | evalW P x ≠ 0} ≤
      #{a ∈ A | MvPolynomial.eval (-γ • a) P.val ≠ 0} := by
    refine (card_le_card (t := (A.filter fun a => MvPolynomial.eval (-γ • a) P.val ≠ 0).image
      (fun a => -γ • a)) fun x hx => ?_).trans card_image_le
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (by_contra fun h => (mem_filter.mp hx).2 (hvan_out x h))
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, (mem_filter.mp hx).2⟩, rfl⟩
  have hU_dim := (Submodule.equivMapOfInjective evalW hevalW_inj (LinearMap.ker ψ)).finrank_eq
  exact ⟨P.val, (MvPolynomial.mem_restrictTotalDegree (σ := Fin n) (m := d) P.val).mp P.prop.2,
    hvan_out, hker_dim.trans (hU_dim.symm ▸ hfsupp.trans hcard_eq)⟩

/-- 3.3 The Ellenberg–Gijswijt theorem: let `α + β + γ = 0`. If the only solutions of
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
      have h0 : α • b + β • b + γ • a = 0 := by
        rw [← add_smul, show α + β = 0 by linear_combination hsum - hγ, zero_smul, hγ, zero_smul,
          add_zero]
      exact (hA b hb b hb a ha h0).2.symm
    have hA1 : #A ≤ 1 := Finset.card_le_one.mpr hsub
    have hm1 : 1 ≤ monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) :=
      card_pos.mpr ⟨fun _ => ⟨0, hq⟩, by simpa [monomialCount] using by positivity⟩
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

/-- 3.4 The bound for sets without three-term progressions over every finite field, the case
`α = β = 1`, `γ = -2` of 3.3: such a subset of `𝔽_qⁿ` has at most `3 m_{(q - 1) n / 3}`
elements. -/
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

/-! ### The exponential cap set bound in `𝔽₃ⁿ` -/

private lemma monomialCount_three_mul_rpow_le (n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (monomialCount 3 n ((2 * n : ℝ) / 3) : ℝ) * x ^ ((2 * n : ℝ) / 3) ≤
      (1 + x + x ^ 2) ^ n := by
  have hterm (e : Fin n → Fin 3) (he : ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ (2 * n : ℝ) / 3) :
      x ^ ((2 * n : ℝ) / 3) ≤ ∏ i : Fin n, x ^ (e i : ℕ) := by
    calc x ^ ((2 * n : ℝ) / 3) ≤ x ^ ((∑ i, (e i : ℕ) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx hx1 he
      _ = x ^ (∑ i, (e i : ℕ)) := Real.rpow_natCast x _
      _ = ∏ i : Fin n, x ^ (e i : ℕ) := (prod_pow_eq_pow_sum _ _ _).symm
  calc (monomialCount 3 n ((2 * n : ℝ) / 3) : ℝ) * x ^ ((2 * n : ℝ) / 3)
      = ∑ _e ∈ univ.filter (fun e : Fin n → Fin 3 =>
          ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ (2 * n : ℝ) / 3), x ^ ((2 * n : ℝ) / 3) := by
        simp [monomialCount]
    _ ≤ ∑ e ∈ univ.filter (fun e : Fin n → Fin 3 =>
          ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ (2 * n : ℝ) / 3), ∏ i : Fin n, x ^ (e i : ℕ) :=
        sum_le_sum fun e he => hterm e (mem_filter.mp he).2
    _ ≤ ∑ e : Fin n → Fin 3, ∏ i : Fin n, x ^ (e i : ℕ) :=
        sum_le_univ_sum_of_nonneg fun e => prod_nonneg fun _ _ => pow_nonneg hx.le _
    _ = ∏ _i : Fin n, ∑ j : Fin 3, x ^ (j : ℕ) :=
        (Fintype.prod_sum (fun (_ : Fin n) (j : Fin 3) => x ^ (j : ℕ))).symm
    _ = (1 + x + x ^ 2) ^ n := by simp [Fin.sum_univ_three, add_assoc]

/-- 3.5 The exponential cap set bound in `𝔽₃ⁿ`: for every `x > 0`,
`|A| ≤ 3 (1 + x + x²)ⁿ / x^(2n/3)`; at `x = (√33 − 1)/8` the base is below `2.756`. -/
theorem card_le_of_threeAPFree_zmod_three {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) {x : ℝ} (hx : 0 < x) :
    (#A : ℝ) ≤ 3 * (1 + x + x ^ 2) ^ n / x ^ ((2 * n : ℝ) / 3) := by
  have hpos : 0 < x ^ ((2 * n : ℝ) / 3) := Real.rpow_pos_of_pos hx _
  rw [le_div_iff₀ hpos]
  by_cases hx1 : x ≤ 1
  · have hEG : (#A : ℝ) ≤ 3 * (monomialCount 3 n ((2 * n : ℝ) / 3) : ℝ) := by
      have h := card_le_of_threeAPFree A hA
      rw [Nat.card_eq_fintype_card, ZMod.card 3] at h
      have hcast : (#A : ℝ) ≤ 3 * (monomialCount 3 n (((3 : ℝ) - 1) * n / 3) : ℝ) := by
        exact_mod_cast h
      rwa [show ((3 : ℝ) - 1) * n / 3 = (2 * n : ℝ) / 3 by ring] at hcast
    calc (#A : ℝ) * x ^ ((2 * n : ℝ) / 3)
        ≤ 3 * (monomialCount 3 n ((2 * n : ℝ) / 3) : ℝ) * x ^ ((2 * n : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hEG hpos.le
      _ = 3 * ((monomialCount 3 n ((2 * n : ℝ) / 3) : ℝ) * x ^ ((2 * n : ℝ) / 3)) := by ring
      _ ≤ 3 * (1 + x + x ^ 2) ^ n := by linarith [monomialCount_three_mul_rpow_le n hx hx1]
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hA3 : (#A : ℝ) ≤ 3 ^ n := by
      exact_mod_cast
        (by simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card 3] using card_le_univ A :
          #A ≤ 3 ^ n)
    have hbase : 3 * x ^ ((2 : ℝ) / 3) ≤ 1 + x + x ^ 2 := by
      have hr : x ^ ((2 : ℝ) / 3) ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (2 : ℝ) / 3 ≤ 1)
      nlinarith [sq_nonneg (x - 1)]
    have hpow : (3 : ℝ) ^ n * x ^ ((2 * n : ℝ) / 3) ≤ (1 + x + x ^ 2) ^ n := by
      have hrpow : x ^ ((2 * n : ℝ) / 3) = (x ^ ((2 : ℝ) / 3)) ^ n := by
        rw [← Real.rpow_natCast (x ^ ((2 : ℝ) / 3)) n, ← Real.rpow_mul hx.le]
        congr 1; ring
      rw [hrpow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase n
    calc (#A : ℝ) * x ^ ((2 * n : ℝ) / 3) ≤ 3 ^ n * x ^ ((2 * n : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hA3 hpos.le
      _ ≤ (1 + x + x ^ 2) ^ n := hpow
      _ ≤ 3 * (1 + x + x ^ 2) ^ n := by linarith [pow_nonneg (by positivity : 0 ≤ 1 + x + x ^ 2) n]

end TauCeti
