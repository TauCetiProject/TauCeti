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
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.MvPolynomial.Monomial.Count
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.FieldTheory.Finite.ExponentReduction
import TauCeti.FieldTheory.Finite.Polynomial
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The polynomial method for three-term progressions and cap sets

This file proves the Croot–Lev–Pach lemma in the form of Ellenberg and Gijswijt, the
Ellenberg–Gijswijt theorem over arbitrary finite fields, the resulting bound for `ThreeAPFree`
sets in `𝔽_qⁿ`, the exponential bound in `𝔽_qⁿ`, and its specialization to cap sets in `𝔽₃ⁿ`.

## Main results

* `TauCeti.rank_matrix_eval_le`: rank bound for the evaluation matrix
  `(a, b) ↦ P(α a + β b)` over a finite field.
* `Finset.card_filter_eval_ne_zero_le`: the Croot–Lev–Pach lemma in the form of Ellenberg and
  Gijswijt.
* `Finset.card_le_three_mul_monomialCount`: the Ellenberg–Gijswijt theorem.
* `Finset.card_le_of_threeAPFree`: the monomial-count bound for `ThreeAPFree` subsets of `𝔽_qⁿ`.
* `Finset.card_le_three_mul_sum_pow_div_of_threeAPFree`: the exponential bound for
  `ThreeAPFree` subsets of `𝔽_qⁿ`.
* `Finset.card_le_of_threeAPFree_zmod_three`: the exponential cap set bound in `𝔽₃ⁿ`.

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

/-! ### The Croot–Lev–Pach lemma -/

section CrootLevPach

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
    ∃ u₁ v₁ u₂ v₂ : (Fin n → Fin (Nat.card F)) → A → F,
      Matrix.of (fun a b : A => MvPolynomial.eval (α • a.val + β • b.val) P) =
        (∑ m ∈ univ.filter (fun m : Fin n → Fin (Nat.card F) =>
            ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2), Matrix.vecMulVec (u₁ m) (v₁ m)) +
          ∑ m ∈ univ.filter (fun m : Fin n → Fin (Nat.card F) =>
              ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2), Matrix.vecMulVec (u₂ m) (v₂ m) := by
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
    MvPolynomial.eval_smul_add_smul, MvPolynomial.eval_sumElim]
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

/-- Rank bound for the Croot–Lev–Pach evaluation matrix: if `P` has total degree at most `d`,
then the `A × A` matrix `(a, b) ↦ P(α • a + β • b)` over a finite field `F` has rank at most
`2 * monomialCount (Nat.card F) n ((d : ℝ) / 2)`. -/
theorem rank_matrix_eval_le {F : Type*} [Field F] [Finite F] {n : ℕ}
    (A : Finset (Fin n → F)) (α β : F) (P : MvPolynomial (Fin n) F) {d : ℕ}
    (hP : P.totalDegree ≤ d) :
    (Matrix.of fun a b : A => MvPolynomial.eval (α • a.val + β • b.val) P).rank ≤
      2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := by
  classical
  let M : Finset (Fin n → Fin (Nat.card F)) :=
    univ.filter fun m => ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2
  obtain ⟨u₁, v₁, u₂, v₂, hBsum⟩ := exists_matrix_eval_eq_sum_vecMulVec A α β P hP
  rw [hBsum]
  calc ((∑ m ∈ M, Matrix.vecMulVec (u₁ m) (v₁ m)) +
          ∑ m ∈ M, Matrix.vecMulVec (u₂ m) (v₂ m)).rank
      ≤ (∑ m ∈ M, Matrix.vecMulVec (u₁ m) (v₁ m)).rank +
          (∑ m ∈ M, Matrix.vecMulVec (u₂ m) (v₂ m)).rank := Matrix.rank_add_le _ _
    _ ≤ #M + #M := Nat.add_le_add
        (TauCeti.rank_sum_vecMulVec_le M u₁ v₁) (TauCeti.rank_sum_vecMulVec_le M u₂ v₂)
    _ = 2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := by
        rw [two_mul, monomialCount_def]

/-- The Croot–Lev–Pach lemma in the form of Ellenberg and Gijswijt: let `α + β + γ = 0`
and let `P` have total degree at most `d`. If `P (α a + β b) = 0` for all distinct `a, b ∈ A`,
then `P (−γ a) ≠ 0` for at most `2 m_{d/2}` elements `a ∈ A`. -/
theorem _root_.Finset.card_filter_eval_ne_zero_le {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {n : ℕ} (A : Finset (Fin n → F)) {α β γ : F} (hsum : α + β + γ = 0)
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hP : P.totalDegree ≤ d)
    (hvan : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → MvPolynomial.eval (α • a + β • b) P = 0) :
    #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} ≤
      2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := by
  have hrank := rank_matrix_eval_le A α β P hP
  let B : Matrix A A F := Matrix.of fun a b => MvPolynomial.eval (α • a.val + β • b.val) P
  have hBdiag : B = Matrix.diagonal (fun a : A => MvPolynomial.eval (-γ • a.val) P) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [B, ← add_smul, eq_neg_of_add_eq_zero_left hsum]
    · simp [B, Matrix.diagonal_apply_ne _ hab, hvan a.val a.prop b.val b.prop
        (Subtype.coe_ne_coe.mpr hab)]
  have hBrank : B.rank ≤ 2 * monomialCount (Nat.card F) n ((d : ℝ) / 2) := hrank
  rw [hBdiag, Matrix.rank_diagonal] at hBrank
  have hcard : #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} =
      Fintype.card {a : A // MvPolynomial.eval (-γ • a.val) P ≠ 0} := by
    rw [Fintype.card_subtype]
    refine card_bij (fun a ha => (⟨a, (mem_filter.mp ha).1⟩ : A))
      (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      fun b hb => ⟨b.val, mem_filter.mpr ⟨b.prop, by simpa using (mem_filter.mp hb).2⟩, rfl⟩
  rw [hcard]
  exact hBrank

end CrootLevPach

/-! ### The Ellenberg–Gijswijt theorem -/

section EllenbergGijswijt

private lemma exists_poly_vanish_outside_image {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {n : ℕ} (A : Finset (Fin n → F)) {γ : F} (hγ : γ ≠ 0) (d : ℕ) :
    ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
      (∀ x ∉ A.image (fun a => -γ • a), MvPolynomial.eval x P = 0) ∧
      monomialCount (Nat.card F) n d - (Nat.card F ^ n - #A) ≤
        #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} := by
  classical
  cases nonempty_fintype F
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  let W := MvPolynomial.restrictDegree (Fin n) F (Nat.card F - 1) ⊓
    MvPolynomial.restrictTotalDegree (Fin n) F d
  let S : Finset (Fin n → F) := A.image (-γ • ·)
  obtain ⟨P, hPW, hvan, hcard⟩ :=
    TauCeti.exists_eval_eq_zero_and_finrank_sub_le_card_filter (W := W) inf_le_left S
  have hScomp : #Sᶜ = Nat.card F ^ n - #A := by
    rw [card_compl, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      card_image_of_injective A (smul_right_injective (Fin n → F) (neg_ne_zero.mpr hγ))]
  have hdim : Module.finrank F W = monomialCount (Nat.card F) n d :=
    TauCeti.finrank_restrictDegree_inf_restrictTotalDegree_eq_monomialCount F hq n d
  have hcard_image : #{x ∈ S | MvPolynomial.eval x P ≠ 0} ≤
      #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} := by
    refine (card_le_card (t := (A.filter fun a => MvPolynomial.eval (-γ • a) P ≠ 0).image
      (-γ • ·)) fun x hx => ?_).trans card_image_le
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, (mem_filter.mp hx).2⟩, rfl⟩
  refine ⟨P, (MvPolynomial.mem_restrictTotalDegree (σ := Fin n) (m := d) P).mp hPW.2, hvan, ?_⟩
  rw [hdim, hScomp] at hcard
  exact hcard.trans hcard_image

/-- The Ellenberg–Gijswijt theorem: let `α + β + γ = 0`. If the only solutions of
`α a₁ + β a₂ + γ a₃ = 0` in `A³` have `a₁ = a₂ = a₃`, then `|A| ≤ 3 m_{(q - 1) n / 3}`. -/
theorem _root_.Finset.card_le_three_mul_monomialCount {F : Type*} [Field F] [Finite F] {n : ℕ}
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
    have hhigh := A.card_filter_eval_ne_zero_le hsum P hPdeg hvan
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
`α = β = 1`, `γ = -2` of `Finset.card_le_three_mul_monomialCount`: such a subset of `𝔽_qⁿ` has at
most `3 m_{(q - 1) n / 3}` elements. -/
theorem _root_.Finset.card_le_of_threeAPFree {F : Type*} [Field F] [Finite F] {n : ℕ}
    (A : Finset (Fin n → F)) (hA : ThreeAPFree (A : Set (Fin n → F))) :
    #A ≤ 3 * monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) := by
  refine A.card_le_three_mul_monomialCount (α := 1) (β := 1) (γ := -2) (by ring) ?_
  intro a₁ ha₁ a₂ ha₂ a₃ ha₃ h0
  have h12 : a₁ + a₂ = a₃ + a₃ := by
    have h2 : (-2 : F) • a₃ = -(a₃ + a₃) := by
      rw [neg_smul, ← one_add_one_eq_two, add_smul, one_smul]
    rw [one_smul, one_smul, h2, ← sub_eq_add_neg] at h0
    exact eq_of_sub_eq_zero h0
  have h13 : a₁ = a₃ := hA ha₁ ha₃ ha₂ h12
  have h23 : a₂ = a₃ := by rw [h13] at h12; exact add_left_cancel h12
  exact ⟨h13.trans h23.symm, h23⟩

end EllenbergGijswijt

/-! ### Exponential cap set bounds -/

/-- Exponential bound for sets without three-term progressions over an arbitrary finite field `F`
of cardinality `q`: for every `x > 0`, `|A| ≤ 3 (∑ j < q, x^j)ⁿ / x^((q - 1)n / 3)`. -/
theorem _root_.Finset.card_le_three_mul_sum_pow_div_of_threeAPFree {F : Type*} [Field F] [Finite F]
    {n : ℕ} (A : Finset (Fin n → F)) (hA : ThreeAPFree (A : Set (Fin n → F))) {x : ℝ}
    (hx : 0 < x) :
    (#A : ℝ) ≤ 3 * (∑ j : Fin (Nat.card F), x ^ (j : ℕ)) ^ n /
      x ^ (((Nat.card F : ℝ) - 1) * n / 3) := by
  let q := Nat.card F
  have hpos : 0 < x ^ (((q : ℝ) - 1) * n / 3) := Real.rpow_pos_of_pos hx _
  rw [le_div_iff₀ hpos]
  by_cases hx1 : x ≤ 1
  · have hEG : (#A : ℝ) ≤ 3 * (monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) := by
      exact_mod_cast A.card_le_of_threeAPFree hA
    calc (#A : ℝ) * x ^ (((q : ℝ) - 1) * n / 3)
        ≤ 3 * (monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) *
            x ^ (((q : ℝ) - 1) * n / 3) := mul_le_mul_of_nonneg_right hEG hpos.le
      _ = 3 * ((monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) *
            x ^ (((q : ℝ) - 1) * n / 3)) := by ring
      _ ≤ 3 * (∑ j : Fin q, x ^ (j : ℕ)) ^ n :=
          mul_le_mul_of_nonneg_left
            (monomialCount_mul_rpow_le q n (((q : ℝ) - 1) * n / 3) hx.le hx1) (by norm_num)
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
        (x.natCast_mul_rpow_le_sum_pow hx.le q)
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
theorem _root_.Finset.card_le_of_threeAPFree_zmod_three {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) {x : ℝ} (hx : 0 < x) :
    (#A : ℝ) ≤ 3 * (1 + x + x ^ 2) ^ n / x ^ ((2 * n : ℝ) / 3) := by
  have h := A.card_le_three_mul_sum_pow_div_of_threeAPFree hA hx
  have hsum : (∑ j : Fin (Nat.card (ZMod 3)), x ^ (j : ℕ)) = 1 + x + x ^ 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card 3, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have hexp : ((Nat.card (ZMod 3) : ℝ) - 1) * n / 3 = (2 * n : ℝ) / 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card 3]
    push_cast
    ring
  rwa [hsum, hexp] at h

end TauCeti
