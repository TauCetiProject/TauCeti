/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.Additive.Polynomial.MonomialCount.Basic
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Croot–Lev–Pach lemma

This file proves the Croot–Lev–Pach matrix rank bound and its Ellenberg–Gijswijt diagonal
evaluation forms over finite semifields and finite fields, bounding the number of nonzero
evaluations of a low-degree polynomial that vanishes off the diagonal; this supplies the upper
bound in polynomial-method proofs for progression-free sets and cap sets.

## Main results

* `TauCeti.cRank_matrix_eval_add_le_two_mul_monomialCount`: cardinal rank bound for the evaluation
  matrix `(a, b) ↦ P (f a + g b)` over a finite semifield `F` and finite variable index type `σ`.
* `Finset.card_filter_eval_add_ne_zero_le_two_mul_monomialCount`: diagonal evaluation bound for
  `(a, b) ↦ P (f a + g b)` over a finite semifield `F`.
* `Finset.card_filter_eval_ne_zero_le_two_mul_monomialCount`: the Croot–Lev–Pach lemma in the form
  of Ellenberg and Gijswijt.

## References

* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_qⁿ` with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343; arXiv:1605.09223v1, Proposition 2.
* E. Croot, V. F. Lev, and P. P. Pach, *Progression-free sets in `ℤ₄ⁿ` are exponentially small*,
  Ann. of Math. 185 (2017), 331–337; arXiv:1605.01506v2, Lemma 1.
-/

noncomputable section

public section

open Finset TauCeti.Combinatorics.Additive.Polynomial

namespace TauCeti

private def reducedExponent (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => k % (q - 1) + 1

private lemma reducedExponent_lt {q : ℕ} (hq : 2 ≤ q) : ∀ k : ℕ, reducedExponent q k < q
  | 0 => by simp only [reducedExponent]; omega
  | k + 1 => by
    have := Nat.mod_lt k (by omega : 0 < q - 1)
    simp only [reducedExponent]; omega

private lemma reducedExponent_le (q : ℕ) : ∀ k : ℕ, reducedExponent q k ≤ k
  | 0 => le_rfl
  | k + 1 => Nat.add_le_add_right (Nat.mod_le k (q - 1)) 1

private lemma pow_reducedExponent {F : Type*} [GroupWithZero F] [Finite F] (t : F) :
    ∀ k : ℕ, t ^ reducedExponent (Nat.card F) k = t ^ k
  | 0 => rfl
  | k + 1 => by
    have hper : t ^ (1 + (Nat.card F - 1)) = t ^ 1 := by
      rw [Nat.add_sub_cancel' Nat.card_pos, pow_one, TauCeti.pow_natCard]
    exact TauCeti.pow_eq_pow_of_modEq_of_pow_add_eq hper (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      ((Nat.mod_modEq k (Nat.card F - 1)).add_right 1)

private abbrev reducedExponentVec {κ : Type*} {q : ℕ} (hq : 2 ≤ q) (g : κ → ℕ) : κ → Fin q :=
  fun i => ⟨reducedExponent q (g i), reducedExponent_lt hq (g i)⟩

private lemma sum_prod_pow_mul_fiberwise {F ι κ : Type*} [Semifield F] [Finite F] [Fintype κ]
    (S : Finset ι) (M : Finset (κ → Fin (Nat.card F))) (g : ι → κ → ℕ)
    (hg : ∀ e ∈ S, reducedExponentVec Finite.one_lt_card (g e) ∈ M) (x : κ → F) (w : ι → F) :
    ∑ e ∈ S, (∏ i, x i ^ g e i) * w e =
      ∑ m ∈ M, (∏ i, x i ^ (m i : ℕ)) *
        ∑ e ∈ S with reducedExponentVec Finite.one_lt_card (g e) = m, w e := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := S)
    (g := fun e => reducedExponentVec Finite.one_lt_card (g e)) (t := M) hg]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hm : reducedExponentVec Finite.one_lt_card (g e) = m := (mem_filter.mp he).2
  congr 1
  exact prod_congr rfl fun i _ => by rw [← pow_reducedExponent (x i) (g e i), ← hm]

open Classical in
private abbrev halfDegFinset (q n d : ℕ) : Finset (Fin n → Fin q) :=
  univ.filter fun m : Fin n → Fin q => ((∑ i, (m i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) / 2

private lemma redVec_mem {q n d : ℕ} (hq : 2 ≤ q) {g : Fin n → ℕ} (hg : ∑ i, g i ≤ d / 2) :
    reducedExponentVec hq g ∈ halfDegFinset q n d := by
  have hle : ((∑ i : Fin n, (reducedExponentVec hq g i : ℕ) : ℕ) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by
    exact_mod_cast (sum_le_sum fun i _ => reducedExponent_le q (g i)).trans hg
  have hdiv : ((d / 2 : ℕ) : ℝ) * 2 ≤ d := by exact_mod_cast Nat.div_mul_le_self d 2
  exact mem_filter.mpr ⟨mem_univ _, hle.trans (by linarith)⟩

private lemma exists_matrix_eval_eq_sum_vecMulVec {F ι κ : Type*} [Semifield F] [Finite F] {n : ℕ}
    (f : ι → Fin n → F) (g : κ → Fin n → F) (P : MvPolynomial (Fin n) F) :
    ∃ (u₁ : (Fin n → Fin (Nat.card F)) → ι → F) (v₁ : (Fin n → Fin (Nat.card F)) → κ → F)
      (u₂ : (Fin n → Fin (Nat.card F)) → ι → F) (v₂ : (Fin n → Fin (Nat.card F)) → κ → F),
      Matrix.of (fun a b => MvPolynomial.eval (f a + g b) P) =
        (∑ m ∈ halfDegFinset (Nat.card F) n P.totalDegree, Matrix.vecMulVec (u₁ m) (v₁ m)) +
          ∑ m ∈ halfDegFinset (Nat.card F) n P.totalDegree, Matrix.vecMulVec (u₂ m) (v₂ m) := by
  classical
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  let d := P.totalDegree
  let M := halfDegFinset (Nat.card F) n d
  -- Lift `P (x + y)` to `Q` in `2n` variables of total degree at most `d`.
  let Q := MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X (Sum.inl i) +
    MvPolynomial.X (Sum.inr i) : Fin n → MvPolynomial (Fin n ⊕ Fin n) F) P
  have hQdeg : Q.totalDegree ≤ d := (MvPolynomial.totalDegree_aeval_le (D := 1) P fun i _ =>
    (MvPolynomial.totalDegree_add _ _).trans <| max_le (MvPolynomial.totalDegree_X (R := F) _).le
      (MvPolynomial.totalDegree_X (R := F) _).le).trans_eq (mul_one _)
  -- Split `Q.support` by whether the left-variable degree is at most `d / 2`.
  let p : (Fin n ⊕ Fin n →₀ ℕ) → Prop := fun e => ∑ i : Fin n, e (Sum.inl i) ≤ d / 2
  let S₁ := Q.support.filter p
  let S₂ := Q.support.filter fun e => ¬ p e
  have hS₂ : ∀ e ∈ S₂, reducedExponentVec hq (fun i => e (Sum.inr i)) ∈ M := fun e he => by
    simp only [S₂, p, mem_filter, not_le] at he
    have htot := (MvPolynomial.le_totalDegree he.1).trans hQdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at htot
    exact redVec_mem hq (by omega)
  have heval (a : ι) (b : κ) :
      MvPolynomial.eval (f a + g b) P = MvPolynomial.eval (Sum.elim (f a) (g b)) Q := by
    simp only [Q, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc]
    exact congrArg (fun x => MvPolynomial.eval x P) (funext fun i => by simp)
  -- Group each half fiberwise by its reduced low-degree exponent vector.
  refine ⟨fun m a => ∏ i, f a i ^ (m i : ℕ),
    fun m b => ∑ e ∈ S₁ with reducedExponentVec hq (fun i => e (Sum.inl i)) = m,
      Q.coeff e * ∏ i, g b i ^ e (Sum.inr i),
    fun m a => ∑ e ∈ S₂ with reducedExponentVec hq (fun i => e (Sum.inr i)) = m,
      Q.coeff e * ∏ i, f a i ^ e (Sum.inl i),
    fun m b => ∏ i, g b i ^ (m i : ℕ), ?_⟩
  ext a b
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    heval, MvPolynomial.eval_eq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [← sum_filter_add_sum_filter_not Q.support p]
  congr 1
  · exact (sum_congr rfl fun _ _ => by ring).trans <| sum_prod_pow_mul_fiberwise S₁ M
      (fun e i => e (Sum.inl i)) (fun e he => redVec_mem hq (mem_filter.mp he).2) (f a) _
  · exact (sum_congr rfl fun _ _ => by ring).trans <| (sum_prod_pow_mul_fiberwise S₂ M
      (fun e i => e (Sum.inr i)) hS₂ (g b) (fun e => Q.coeff e * ∏ i, f a i ^ e (Sum.inl i))).trans
      (sum_congr rfl fun _ _ => by ring)

/-- Cardinal rank bound for the Croot–Lev–Pach evaluation matrix: for any polynomial `P` in
`σ`-indexed variables (`σ` finite) over a finite semifield `F` and arbitrary maps `f : ι → σ → F`
and `g : κ → σ → F`, the matrix `(a, b) ↦ P (f a + g b)` has cardinal rank at most
`2 * monomialCount (Nat.card F) (Nat.card σ) ((P.totalDegree : ℝ) / 2)`. -/
theorem cRank_matrix_eval_add_le_two_mul_monomialCount {F ι κ σ : Type*} [Semifield F] [Finite F]
    [Finite σ] (f : ι → σ → F) (g : κ → σ → F) (P : MvPolynomial σ F) :
    (Matrix.of fun a b => MvPolynomial.eval (f a + g b) P).cRank ≤
      2 * monomialCount (Nat.card F) (Nat.card σ) ((P.totalDegree : ℝ) / 2) := by
  classical
  let e := Finite.equivFin σ
  let P' := MvPolynomial.rename e P
  have hmat : (Matrix.of fun a b => MvPolynomial.eval (f a + g b) P) =
      Matrix.of fun a b => MvPolynomial.eval ((f a ∘ e.symm) + (g b ∘ e.symm)) P' := by
    ext a b
    simp only [Matrix.of_apply, P', MvPolynomial.eval_rename]
    exact congrArg (fun x => MvPolynomial.eval x P) (funext fun i => by simp)
  let M := halfDegFinset (Nat.card F) (Nat.card σ) P'.totalDegree
  obtain ⟨u₁, v₁, u₂, v₂, hBsum⟩ :=
    exists_matrix_eval_eq_sum_vecMulVec (fun a => f a ∘ e.symm) (fun b => g b ∘ e.symm) P'
  have hsum_eq : (∑ m ∈ M, Matrix.vecMulVec (u₁ m) (v₁ m)) +
      ∑ m ∈ M, Matrix.vecMulVec (u₂ m) (v₂ m) =
      ∑ m ∈ M.disjSum M, Matrix.vecMulVec (Sum.elim u₁ u₂ m) (Sum.elim v₁ v₂ m) :=
    (sum_disjSum M M
      fun m => Matrix.vecMulVec (Sum.elim u₁ u₂ m) (Sum.elim v₁ v₂ m)).symm
  rw [hmat, hBsum, hsum_eq]
  refine (Matrix.cRank_sum_vecMulVec_le (M.disjSum M) _ _).trans ?_
  rw [card_disjSum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, ← monomialCount_eq_card_filter]
  gcongr
  exact monomialCount_mono _ _ (by gcongr; exact MvPolynomial.totalDegree_rename_le e P)

/-- Diagonal evaluation form of the Croot–Lev–Pach lemma over a finite semifield `F`: for a finite
variable index type `σ`, a finset `A : Finset ι`, maps `f g : ι → σ → F`, and a polynomial
`P : MvPolynomial σ F` such that `P (f a + g b) = 0` for all distinct `a, b ∈ A`, the number of
`a ∈ A` with `P (f a + g a) ≠ 0` is at most
`2 * monomialCount (Nat.card F) (Nat.card σ) ((P.totalDegree : ℝ) / 2)`. -/
theorem _root_.Finset.card_filter_eval_add_ne_zero_le_two_mul_monomialCount {F ι σ : Type*}
    [Semifield F] [Finite F] [DecidableEq F] [Finite σ] (A : Finset ι) (f g : ι → σ → F)
    (P : MvPolynomial σ F)
    (hvan : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → MvPolynomial.eval (f a + g b) P = 0) :
    #{a ∈ A | MvPolynomial.eval (f a + g a) P ≠ 0} ≤
      2 * monomialCount (Nat.card F) (Nat.card σ) ((P.totalDegree : ℝ) / 2) := by
  let S := A.filter fun a => MvPolynomial.eval (f a + g a) P ≠ 0
  let B : Matrix S S F := Matrix.of fun a b => MvPolynomial.eval (f a.val + g b.val) P
  have hcard : (S.card : Cardinal) = B.cRank := by
    simpa only [Cardinal.mk_fintype, Fintype.card_coe, Cardinal.lift_natCast] using
      (B.cRank_eq_lift_mk_of_diag_ne_zero_of_offDiag_eq_zero
        (fun a => (mem_filter.mp a.prop).2)
        (fun a b hab => hvan a.val (mem_filter.mp a.prop).1 b.val (mem_filter.mp b.prop).1
          (Subtype.coe_ne_coe.mpr hab))).symm
  have hle : (S.card : Cardinal) ≤
      ↑(2 * monomialCount (Nat.card F) (Nat.card σ) ((P.totalDegree : ℝ) / 2)) :=
    hcard.trans_le <| by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        cRank_matrix_eval_add_le_two_mul_monomialCount (fun a : S => f a.val)
          (fun b : S => g b.val) P
  exact Nat.cast_le.mp hle

/-- The Croot–Lev–Pach lemma in the form of Ellenberg and Gijswijt: over a finite field `F` of
cardinality `q = Nat.card F` and a finite variable index type `σ`, let `A ⊆ σ → F` and let
`α + β + γ = 0`. If `P (α • a + β • b) = 0` for all distinct `a, b ∈ A`, then `P (-γ • a) ≠ 0` for
at most `2 * monomialCount (Nat.card F) (Nat.card σ) ((P.totalDegree : ℝ) / 2)` elements
`a ∈ A`. -/
theorem _root_.Finset.card_filter_eval_ne_zero_le_two_mul_monomialCount {F σ : Type*} [Field F]
    [Finite F] [DecidableEq F] [Finite σ] (A : Finset (σ → F)) {α β γ : F}
    (hsum : α + β + γ = 0) (P : MvPolynomial σ F)
    (hvan : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → MvPolynomial.eval (α • a + β • b) P = 0) :
    #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} ≤
      2 * monomialCount (Nat.card F) (Nat.card σ) ((P.totalDegree : ℝ) / 2) := by
  have hdiag (a : σ → F) : α • a + β • a = -γ • a := by
    rw [← add_smul, eq_neg_of_add_eq_zero_left hsum]
  simpa only [hdiag] using A.card_filter_eval_add_ne_zero_le_two_mul_monomialCount
    (fun a => α • a) (fun b => β • b) P hvan

end TauCeti
