/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block
import TauCeti.LinearAlgebra.Matrix.Pfaffian.DividedPower
import TauCeti.Order.Sum.Order

/-!
# Pfaffian of block diagonal matrices, congruence, and Cayley's identity

For an alternating matrix `A` (`Aᵀ = -A` with zero diagonal) over any commutative ring `R`, this
file proves `Matrix.pfaffian_fromBlocks_diagonal` (`(diag(A, B)).pfaffian = A.pfaffian *
B.pfaffian`), congruence `Matrix.pfaffian_mul_mul_transpose` (`(P * A * Pᵀ).pfaffian = P.det *
A.pfaffian`), and **Cayley's theorem** `Matrix.pfaffian_sq` (`A.pfaffian ^ 2 = A.det`), proved over
`ℤ`-polynomials so division by `n !` and `2` is avoided.
-/

public section

open Finset

namespace Matrix

section BlockDiagonal

variable {α β R : Type*} [LinearOrder α] [LinearOrder β] [CommRing R]

private lemma isBot_toLex_inl_zero {n : ℕ} :
    IsBot (toLex (Sum.inl 0) : Fin (n + 1) ⊕ₗ β) := fun x ↦ by
  obtain ⟨a | b, rfl⟩ := toLex.surjective x
  · exact Sum.Lex.inl_le_inl_iff.mpr (Fin.zero_le a)
  · exact Sum.Lex.inl_le_inr _ _

private def sumLexInrEquiv {n : ℕ} {p : Fin (n + 2) ⊕ₗ β → Prop}
    (hp : ∀ b, p (toLex (Sum.inr b))) : β ≃o {b : β // p (toLex (Sum.inr b))} :=
  { toFun := fun b ↦ ⟨b, hp b⟩
    invFun := fun b ↦ b.val
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

private def sumLexDropLeft {n : ℕ} (j : Fin (n + 1)) :
    Fin n ⊕ₗ β ≃o {x : Fin (n + 2) ⊕ₗ β // x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inl j.succ)} :=
  let p (x : Fin (n + 2) ⊕ₗ β) := x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inl j.succ)
  let lift : {y : Fin (n + 1) // y ≠ j} ≃o {a : Fin (n + 2) // p (toLex (Sum.inl a))} :=
    { toFun := fun y ↦ ⟨y.val.succ,
        fun h ↦ Fin.succ_ne_zero _ (Sum.inl.inj (ofLex.injective.eq_iff.mp h)),
        fun h ↦ y.property (Fin.succ_injective _ (Sum.inl.inj (ofLex.injective.eq_iff.mp h)))⟩
      invFun := fun a ↦
        ⟨a.val.pred (fun h ↦ a.property.1 (congrArg (toLex ∘ Sum.inl) h)),
          fun h ↦ a.property.2 (congrArg (toLex ∘ Sum.inl) (by rw [← h, Fin.succ_pred]))⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp))
      right_inv := fun a ↦ Subtype.ext
        (Fin.succ_pred a.val fun h ↦ a.property.1 (congrArg (toLex ∘ Sum.inl) h))
      map_rel_iff' := Fin.succ_le_succ_iff }
  (((finSuccAboveOrderIso j).trans lift).sumLexCongr
    (sumLexInrEquiv fun _ ↦ ⟨by simp, by simp⟩)).trans OrderIso.subtypeSumLex.symm

private lemma sumLexDropLeft_apply_inl {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    (sumLexDropLeft (β := β) j (toLex (Sum.inl i))).val = toLex (Sum.inl (j.succAbove i).succ) := by
  simp [sumLexDropLeft, finSuccAboveOrderIso_apply]

private lemma sumLexDropLeft_apply_inr {n : ℕ} (j : Fin (n + 1)) (b : β) :
    (sumLexDropLeft (β := β) j (toLex (Sum.inr b))).val = toLex (Sum.inr b) := by
  simp [sumLexDropLeft, sumLexInrEquiv]

private def sumLexNeInlZeroEquiv (n : ℕ) :
    Fin (n + 1) ⊕ β ≃ {x : Fin (n + 2) ⊕ₗ β // x ≠ toLex (Sum.inl 0)} :=
  let p (x : Fin (n + 2) ⊕ₗ β) := x ≠ toLex (Sum.inl 0)
  let eLeft : Fin (n + 1) ≃o {a : Fin (n + 2) // p (toLex (Sum.inl a))} :=
    (finSuccAboveOrderIso (0 : Fin (n + 2))).trans
      { toFun := fun a ↦ ⟨a.val, fun h ↦ a.property (Sum.inl.inj (ofLex.injective.eq_iff.mp h))⟩
        invFun := fun a ↦ ⟨a.val, fun h ↦ a.property (congrArg (toLex ∘ Sum.inl) h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  toLex.trans ((eLeft.sumLexCongr (sumLexInrEquiv fun _ h ↦ by simp at h)).trans
    (OrderIso.subtypeSumLex (p := p)).symm).toEquiv

private lemma sumLexNeInlZeroEquiv_inl {n : ℕ} (j : Fin (n + 1)) :
    (sumLexNeInlZeroEquiv (β := β) n (Sum.inl j) : Fin (n + 2) ⊕ₗ β) = toLex (Sum.inl j.succ) := by
  simp [sumLexNeInlZeroEquiv, finSuccAboveOrderIso_apply]

private lemma sumLexNeInlZeroEquiv_inr {n : ℕ} (b : β) :
    (sumLexNeInlZeroEquiv (β := β) n (Sum.inr b) : Fin (n + 2) ⊕ₗ β) = toLex (Sum.inr b) := by
  simp [sumLexNeInlZeroEquiv, sumLexInrEquiv]

variable [Fintype β]

private lemma card_filter_lt_inl_succ {n : ℕ} {β : Type*} [LinearOrder β] [Fintype β]
    (j : Fin (n + 1)) :
    #{x : Fin (n + 2) ⊕ₗ β | toLex (Sum.inl 0) < x ∧ x < toLex (Sum.inl j.succ)} = j := by
  have hset : univ.filter (fun x : Fin (n + 2) ⊕ₗ β ↦
        toLex (Sum.inl 0) < x ∧ x < toLex (Sum.inl j.succ)) =
      (Finset.Ioo (0 : Fin (n + 2)) j.succ).map
        ⟨toLex ∘ Sum.inl, toLex.injective.comp Sum.inl_injective⟩ := by
    ext x; obtain ⟨a | b, rfl⟩ := toLex.surjective x
    · simp
    · simp [not_lt_of_ge (Sum.Lex.inl_le_inr j.succ b)]
  rw [hset, card_map, Fin.card_Ioo]; simp

private lemma pfaffian_fromBlocks_diagonal_succ_succ_minor {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (B : Matrix β β R) (j : Fin (n + 1)) :
    let M : Matrix (Fin (n + 2) ⊕ₗ β) (Fin (n + 2) ⊕ₗ β) R :=
      (fromBlocks A (0 : Matrix (Fin (n + 2)) β R) 0 B).submatrix ofLex ofLex
    (M.submatrix (Subtype.val : {x // x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inl j.succ)} → _)
      Subtype.val).pfaffian =
      ((fromBlocks (A.submatrix (fun i ↦ (j.succAbove i).succ) (fun i ↦ (j.succAbove i).succ))
        0 0 B).submatrix ofLex ofLex).pfaffian := by
  intro M
  have hdrop : M.submatrix (Subtype.val ∘ sumLexDropLeft (β := β) j)
        (Subtype.val ∘ sumLexDropLeft (β := β) j) =
      (fromBlocks (A.submatrix (fun i ↦ (j.succAbove i).succ)
        (fun i ↦ (j.succAbove i).succ)) 0 0 B).submatrix ofLex ofLex := by
    ext x y
    obtain ⟨a | b, rfl⟩ := toLex.surjective x <;> obtain ⟨a' | b', rfl⟩ := toLex.surjective y <;>
      simp [M, submatrix_apply, sumLexDropLeft_apply_inl, sumLexDropLeft_apply_inr]
  rw [← pfaffian_submatrix_orderIso _ (sumLexDropLeft (β := β) j), submatrix_submatrix]
  exact congrArg Matrix.pfaffian hdrop

private lemma pfaffian_fromBlocks_diagonal_succ_succ {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (B : Matrix β β R)
    (hIH : ∀ j : Fin (n + 1),
      ((fromBlocks (A.submatrix (fun i ↦ (j.succAbove i).succ) (fun i ↦ (j.succAbove i).succ))
          0 0 B).submatrix ofLex ofLex).pfaffian =
        (A.submatrix (fun i ↦ (j.succAbove i).succ)
          (fun i ↦ (j.succAbove i).succ)).pfaffian * B.pfaffian) :
    ((fromBlocks A 0 0 B).submatrix ofLex ofLex).pfaffian = A.pfaffian * B.pfaffian := by
  let M : Matrix (Fin (n + 2) ⊕ₗ β) (Fin (n + 2) ⊕ₗ β) R :=
    (fromBlocks A (0 : Matrix (Fin (n + 2)) β R) 0 B).submatrix ofLex ofLex
  change M.pfaffian = A.pfaffian * B.pfaffian
  rw [pfaffian_eq_sum_mul_pfaffian_submatrix M isBot_toLex_inl_zero]
  let eqv := sumLexNeInlZeroEquiv (β := β) n
  have hsum : (∑ i : {x : Fin (n + 2) ⊕ₗ β // x ≠ toLex (Sum.inl 0)},
      (-1) ^ #{x | toLex (Sum.inl 0) < x ∧ x < i.val} * M (toLex (Sum.inl 0)) i.val *
        (M.submatrix (Subtype.val : {x // x ≠ toLex (Sum.inl 0) ∧ x ≠ i.val} → _)
          Subtype.val).pfaffian) = _ :=
    (eqv.sum_comp _).symm
  refine hsum.trans ?_
  rw [Fintype.sum_sum_type]
  rw [show (∑ y : β,
      (-1) ^ #{x | toLex (Sum.inl 0) < x ∧ x < (eqv (Sum.inr y) : Fin (n + 2) ⊕ₗ β)} *
        M (toLex (Sum.inl 0)) (eqv (Sum.inr y) : Fin (n + 2) ⊕ₗ β) *
          (M.submatrix (Subtype.val : {x // x ≠ toLex (Sum.inl 0) ∧
            x ≠ (eqv (Sum.inr y) : Fin (n + 2) ⊕ₗ β)} → _) Subtype.val).pfaffian) = 0 from
      sum_eq_zero fun y _ ↦ by simp [M, eqv, sumLexNeInlZeroEquiv_inr, submatrix_apply],
    add_zero, pfaffian_succ_row A, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  have hjval : (eqv (Sum.inl j) : Fin (n + 2) ⊕ₗ β) = toLex (Sum.inl j.succ) :=
    sumLexNeInlZeroEquiv_inl j
  rw [hjval, card_filter_lt_inl_succ]
  have hmin := (pfaffian_fromBlocks_diagonal_succ_succ_minor A B j).trans (hIH j)
  simpa [M, submatrix_apply, mul_assoc] using congrArg
    ((-1) ^ (j : ℕ) * M (toLex (Sum.inl 0)) (toLex (Sum.inl j.succ)) * ·) hmin

private theorem pfaffian_fromBlocks_diagonal_fin :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (B : Matrix β β R),
      ((fromBlocks A 0 0 B).submatrix ofLex ofLex).pfaffian = A.pfaffian * B.pfaffian
  | 0, A, B => by
    let e : Fin 0 ⊕ₗ β ≃o β :=
      { toFun := fun x ↦ match ofLex x with | Sum.inl a => a.elim0 | Sum.inr b => b
        invFun := fun b ↦ toLex (Sum.inr b)
        left_inv := fun x ↦ by obtain ⟨a | b, rfl⟩ := toLex.surjective x; exacts [a.elim0, rfl]
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦ by
          obtain ⟨a | b, rfl⟩ := toLex.surjective x; · exact a.elim0
          obtain ⟨a' | b', rfl⟩ := toLex.surjective y; · exact a'.elim0
          exact (Sum.Lex.inr_le_inr_iff (α := Fin 0)).symm }
    have hsub : B.submatrix e e =
        (fromBlocks A (0 : Matrix (Fin 0) β R) 0 B).submatrix ofLex ofLex :=
      Matrix.ext fun x y ↦ by
        obtain ⟨a | b, rfl⟩ := toLex.surjective x; · exact a.elim0
        obtain ⟨a' | b', rfl⟩ := toLex.surjective y; · exact a'.elim0
        rfl
    rw [← hsub, pfaffian_submatrix_orderIso, pfaffian_of_isEmpty A, one_mul]
  | 1, A, B => by
    rw [pfaffian_eq_sum_mul_pfaffian_submatrix _ (isBot_toLex_inl_zero (n := 0)),
      pfaffian_eq_zero_of_odd_card A (by simp), zero_mul]
    refine sum_eq_zero fun b _ ↦ ?_
    rcases b with ⟨x, hx⟩
    obtain ⟨a | y, rfl⟩ := toLex.surjective x
    · exact (hx (congrArg (toLex ∘ Sum.inl) (Fin.eq_zero a))).elim
    · simp [submatrix_apply]
  | n + 2, A, B =>
    pfaffian_fromBlocks_diagonal_succ_succ A B fun _ ↦ pfaffian_fromBlocks_diagonal_fin n _ B

/-- The Pfaffian of a block diagonal matrix is the product of the Pfaffians of its diagonal
blocks. -/
theorem pfaffian_fromBlocks_diagonal [Fintype α] (A : Matrix α α R) (B : Matrix β β R) :
    ((fromBlocks A 0 0 B).submatrix ofLex ofLex).pfaffian = A.pfaffian * B.pfaffian := by
  let e := Fintype.orderIsoFinOfCardEq α rfl
  have hsub : ((fromBlocks A 0 0 B).submatrix ofLex ofLex).submatrix (e.sumLexCongr (.refl β))
        (e.sumLexCongr (.refl β)) =
      (fromBlocks (A.submatrix e e) 0 0 B).submatrix ofLex ofLex := by
    ext x y
    obtain ⟨a | b, rfl⟩ := toLex.surjective x <;> obtain ⟨a' | b', rfl⟩ := toLex.surjective y <;>
      simp [submatrix_apply]
  rw [← pfaffian_submatrix_orderIso ((fromBlocks A 0 0 B).submatrix ofLex ofLex)
    (e.sumLexCongr (.refl β)), hsub, pfaffian_fromBlocks_diagonal_fin, pfaffian_submatrix_orderIso]

end BlockDiagonal

section Congruence

private noncomputable def genericAlt {m : ℕ} {σ : Type*} (v : Fin m × Fin m → σ) :
    Matrix (Fin m) (Fin m) (MvPolynomial σ ℤ) := fun i j ↦
  if i < j then MvPolynomial.X (v (i, j)) else if j < i then -MvPolynomial.X (v (j, i)) else 0

private lemma genericAlt_transpose {m : ℕ} {σ : Type*} (v : Fin m × Fin m → σ) :
    (genericAlt v)ᵀ = -genericAlt v := Matrix.ext fun i j ↦ by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [genericAlt, h, lt_asymm h]
  · simp [genericAlt]
  · simp [genericAlt, h, lt_asymm h]

private lemma genericAlt_diag {m : ℕ} {σ : Type*} (v : Fin m × Fin m → σ) (i : Fin m) :
    genericAlt v i i = 0 := by simp [genericAlt]

private lemma genericAlt_map {m : ℕ} {σ R : Type*} [CommRing R] (v : Fin m × Fin m → σ)
    (f : σ → R) (A : Matrix (Fin m) (Fin m) R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0)
    (hf : ∀ i j, i < j → f (v (i, j)) = A i j) :
    (genericAlt v).map (MvPolynomial.eval₂Hom (Int.castRingHom R) f) = A := by
  refine Matrix.ext fun i j ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [genericAlt, hf i j h, h]
  · simp [genericAlt, hAd i]
  · have hij : A i j = -A j i := by simpa using congrArg (fun M : Matrix _ _ R ↦ M j i) hAs
    simp [genericAlt, h, lt_asymm h, hf j i h, hij]

private lemma sum_lt_add_eq_double_sum {m : ℕ} {G : Type*} [AddCommGroup G]
    (F : Fin m → Fin m → G) (hdiag : ∀ i, F i i = 0) :
    ∑ p ∈ univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), (F p.1 p.2 + F p.2 p.1) =
      ∑ i : Fin m, ∑ j : Fin m, F i j := by
  have h1 : ∑ p ∈ univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), F p.1 p.2 =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then F i j else 0 := by
    simp only [sum_filter, Fintype.sum_prod_type]
  have h2 : ∑ p ∈ univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), F p.2 p.1 =
      ∑ i : Fin m, ∑ j : Fin m, if j < i then F i j else 0 := by
    simp only [sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [sum_add_distrib, h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, lt_asymm h]
    · simp [hdiag i]
    · simp [h, lt_asymm h]

private lemma sum_lt_mul_sub_eq_sum_mul_matrix {m k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0)
    (P : Matrix (Fin k) (Fin m) R) (a b : Fin k) :
    ∑ p ∈ univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (P a p.1 * P b p.2 - P a p.2 * P b p.1) * A p.1 p.2 =
      (P * A * Pᵀ) a b := by
  have hji (i j : Fin m) : A j i = -A i j := by
    simpa using congrArg (fun M : Matrix _ _ R ↦ M i j) hAs
  have hL : ∑ p ∈ univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (P a p.1 * P b p.2 - P a p.2 * P b p.1) * A p.1 p.2 =
      ∑ p ∈ univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (P a p.1 * A p.1 p.2 * P b p.2 + P a p.2 * A p.2 p.1 * P b p.1) :=
    sum_congr rfl fun p _ ↦ by rw [hji p.1 p.2]; ring
  rw [hL, sum_lt_add_eq_double_sum (fun i j ↦ P a i * A i j * P b j) fun i ↦ by simp [hAd i],
    Matrix.mul_apply, Finset.sum_comm]
  simp_rw [Matrix.mul_apply, transpose_apply, sum_mul]

private lemma exterior_ι_mul_ι_sum {k : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u v : Fin k → R) (e : Fin k → M) :
    ExteriorAlgebra.ι R (∑ a, u a • e a) * ExteriorAlgebra.ι R (∑ b, v b • e b) =
      ∑ q ∈ univ.filter (fun q : Fin k × Fin k ↦ q.1 < q.2),
        (u q.1 * v q.2 - u q.2 * v q.1) •
          (ExteriorAlgebra.ι R (e q.1) * ExteriorAlgebra.ι R (e q.2)) := by
  simp only [map_sum, LinearMap.map_smul, sum_mul, mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (v _) (u _)]
  rw [← sum_lt_add_eq_double_sum
    (fun a b ↦ (u a * v b) • (ExteriorAlgebra.ι R (e a) * ExteriorAlgebra.ι R (e b)))
    fun a ↦ by simp]
  refine sum_congr rfl fun q _ ↦ ?_
  have hs := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) (e q.2) (e q.1))
  rw [hs, smul_neg, ← neg_smul, mul_comm (u q.2) (v q.1), ← add_smul, ← sub_eq_add_neg]

private lemma exterior_twoForm_congruence {m k : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (A : Matrix (Fin m) (Fin m) R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0)
    (P : Matrix (Fin k) (Fin m) R) (e : Fin k → M) :
    ∑ p ∈ univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        A p.1 p.2 • (ExteriorAlgebra.ι R (∑ a, P a p.1 • e a) *
          ExteriorAlgebra.ι R (∑ b, P b p.2 • e b)) =
      ∑ q ∈ univ.filter (fun q : Fin k × Fin k ↦ q.1 < q.2),
        (P * A * Pᵀ) q.1 q.2 • (ExteriorAlgebra.ι R (e q.1) * ExteriorAlgebra.ι R (e q.2)) := by
  simp_rw [exterior_ι_mul_ι_sum, smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← sum_smul]
  congr 1
  simp_rw [mul_comm (A _ _), mul_comm (P q.2 _)]
  exact sum_lt_mul_sub_eq_sum_mul_matrix A hAs hAd P q.1 q.2

private lemma pfaffian_mul_mul_transpose_generic (n : ℕ) :
    let S := MvPolynomial (Fin (2 * n) × Fin (2 * n) ⊕ Fin (2 * n) × Fin (2 * n)) ℤ
    let A₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) S := genericAlt Sum.inl
    let P₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) S :=
      Matrix.of fun i j ↦ MvPolynomial.X (.inr (i, j))
    (P₀ * A₀ * P₀ᵀ).pfaffian = P₀.det * A₀.pfaffian := by
  intro S A₀ P₀
  let b := Pi.basisFun S (Fin (2 * n))
  let e : Fin (2 * n) → (Fin (2 * n) → S) := ⇑b
  let v : Fin (2 * n) → (Fin (2 * n) → S) := fun j ↦ ∑ a, P₀ a j • e a
  have hpow := congrArg (· ^ n)
    (exterior_twoForm_congruence A₀ (genericAlt_transpose Sum.inl) (genericAlt_diag Sum.inl) P₀ e)
  have h1 := ExteriorAlgebra.ι_add_mul_swap (R := S) (M := Fin (2 * n) → S)
  have h2 := ExteriorAlgebra.ι_sq_zero (R := S) (M := Fin (2 * n) → S)
  rw [← TauCeti.factorial_smul_pairDividedPower (fun i j ↦ h1 (v i) (v j)) (fun i ↦ h2 (v i))
        (fun p ↦ A₀ p.1 p.2) _ n,
      ← TauCeti.factorial_smul_pairDividedPower (fun i j ↦ h1 (e i) (e j)) (fun i ↦ h2 (e i))
        (fun p ↦ (P₀ * A₀ * P₀ᵀ) p.1 p.2) _ n,
      TauCeti.pairDividedPower_eq_pfaffian_smul_prod_ofFn (fun i j ↦ h1 (v i) (v j))
        (fun i ↦ h2 (v i)) A₀,
      TauCeti.pairDividedPower_eq_pfaffian_smul_prod_ofFn (fun i j ↦ h1 (e i) (e j))
        (fun i ↦ h2 (e i)) (P₀ * A₀ * P₀ᵀ)] at hpow
  have hv_prod : (List.ofFn fun i ↦ ExteriorAlgebra.ι S (v i)).prod =
      P₀.det • (List.ofFn fun i ↦ ExteriorAlgebra.ι S (e i)).prod := by
    have hv' : v = fun j ↦ ∑ a, P₀ᵀ j a • e a := funext fun j ↦ by simp [v, transpose_apply]
    have hm := congrArg Subtype.val (exteriorPower.ιMulti_sum_smul (R := S) P₀ᵀ e)
    simpa [ExteriorAlgebra.ιMulti_apply, hv', exteriorPower.ιMulti_apply_coe, det_transpose]
      using hm
  rw [hv_prod, ← Nat.cast_smul_eq_nsmul S, ← Nat.cast_smul_eq_nsmul S] at hpow
  have hw : (exteriorPower.ιMulti S (2 * n) e : ExteriorAlgebra S (Fin (2 * n) → S)) =
      (List.ofFn fun i ↦ ExteriorAlgebra.ι S (e i)).prod := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  have hsub : ((n.factorial : S) * (A₀.pfaffian * P₀.det)) • exteriorPower.ιMulti S (2 * n) e =
      ((n.factorial : S) * (P₀ * A₀ * P₀ᵀ).pfaffian) • exteriorPower.ιMulti S (2 * n) e :=
    Subtype.ext <| by simpa [hw, smul_smul, mul_assoc] using hpow
  have hcoord := congrArg b.exteriorPowerTopEquiv hsub
  simp only [e, map_smul, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Module.Basis.det_self,
    smul_eq_mul, mul_one] at hcoord
  have hfac : (n.factorial : S) ≠ 0 := fun h ↦
    absurd (congrArg (MvPolynomial.eval 0) h) (by simpa using Nat.factorial_ne_zero n)
  exact (mul_left_cancel₀ hfac hcoord.symm).trans (mul_comm _ _)

private theorem pfaffian_mul_mul_transpose_fin {R : Type*} [CommRing R] (n : ℕ)
    (A P : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) :
    (P * A * Pᵀ).pfaffian = P.det * A.pfaffian := by
  let S := MvPolynomial (Fin (2 * n) × Fin (2 * n) ⊕ Fin (2 * n) × Fin (2 * n)) ℤ
  let f : Fin (2 * n) × Fin (2 * n) ⊕ Fin (2 * n) × Fin (2 * n) → R :=
    Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ P p.1 p.2)
  let φ : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) f
  have hAmap := genericAlt_map Sum.inl f A hAs hAd fun _ _ _ ↦ rfl
  let P₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) S :=
    Matrix.of fun i j ↦ MvPolynomial.X (.inr (i, j))
  have hPmap : P₀.map φ = P := Matrix.ext fun i j ↦ by
    simp only [P₀, map_apply, of_apply]; exact MvPolynomial.eval₂Hom_X' _ _ _
  have hres := congrArg φ (pfaffian_mul_mul_transpose_generic n)
  change φ ((P₀ * genericAlt Sum.inl * P₀ᵀ).pfaffian) =
    φ (P₀.det * (genericAlt Sum.inl).pfaffian) at hres
  rwa [← pfaffian_map, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    map_mul, RingHom.map_det, RingHom.mapMatrix_apply, ← pfaffian_map, hAmap, hPmap] at hres

variable {α R : Type*} [Fintype α] [LinearOrder α] [DecidableEq α] [CommRing R]

/-- **Pfaffian congruence.** For an alternating matrix `A` (`Aᵀ = -A` with zero diagonal) and any
square matrix `P`, `(P * A * Pᵀ).pfaffian = P.det * A.pfaffian`. -/
theorem pfaffian_mul_mul_transpose (A P : Matrix α α R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) :
    (P * A * Pᵀ).pfaffian = P.det * A.pfaffian := by
  by_cases he : Even (Fintype.card α)
  · obtain ⟨n, hn⟩ := he
    have hcard : Fintype.card α = 2 * n := by omega
    let e := Fintype.orderIsoFinOfCardEq α hcard
    rw [← pfaffian_submatrix_orderIso A e, ← pfaffian_submatrix_orderIso (P * A * Pᵀ) e,
      ← det_submatrix_equiv_self e.toEquiv P]
    simp only [← OrderIso.coe_toEquiv]
    rw [← submatrix_mul_equiv _ _ e.toEquiv e.toEquiv e.toEquiv,
      ← submatrix_mul_equiv _ _ e.toEquiv e.toEquiv e.toEquiv, ← transpose_submatrix]
    exact pfaffian_mul_mul_transpose_fin n (A.submatrix e e) (P.submatrix e e)
      (by ext i j; simpa using congrArg (fun M : Matrix α α R ↦ M (e i) (e j)) hAs)
      fun i ↦ hAd (e i)
  · rw [Nat.not_even_iff_odd] at he
    rw [pfaffian_eq_zero_of_odd_card _ he, pfaffian_eq_zero_of_odd_card A he, mul_zero]

/-- **Pfaffian congruence** (right action): `(Pᵀ * A * P).pfaffian = P.det * A.pfaffian`. -/
theorem pfaffian_transpose_mul_mul (A P : Matrix α α R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) :
    (Pᵀ * A * P).pfaffian = P.det * A.pfaffian := by
  simpa [transpose_transpose, det_transpose] using
    pfaffian_mul_mul_transpose A Pᵀ hAs hAd

private lemma neg_one_pow_two_mul_sub_one_div_two (k : ℕ) :
    (-1 : ℤ) ^ (2 * k * (2 * k - 1) / 2) = (-1) ^ k := by
  rcases k with _ | k
  · simp
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) * (2 * k + 1) = (k + 1) * (2 * k + 1) * 2 by ring,
      Nat.mul_div_cancel _ two_pos, pow_mul', Odd.neg_one_pow ⟨k, by ring⟩]

private lemma fromBlocks_one_det_and_mul {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (hAs : Aᵀ = -A) :
    let Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := fromBlocks 1 1 1 (-1)
    let D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := fromBlocks A 0 0 (-A)
    Q.det = (-2 : R) ^ m ∧ Qᵀ * D * Q = fromBlocks 0 ((2 : R) • A) (-((2 : R) • A)ᵀ) 0 := by
  intro Q D
  refine ⟨?_, ?_⟩
  · have h22 : (-1 : Matrix (Fin m) (Fin m) R) + -1 = (-2 : R) • 1 := Matrix.ext fun i j ↦ by
      by_cases h : i = j
      · simp [h]; ring
      · simp [h]
    have htri : fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 (-1) 1 * Q =
        fromBlocks 1 1 0 ((-2 : R) • 1) := by
      simp only [Q, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, neg_one_mul,
        Matrix.zero_mul, add_zero, neg_add_cancel, h22]
    have hmul := congrArg Matrix.det htri
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul, one_mul,
      det_smul, det_one, Fintype.card_fin] at hmul
    simpa [smul_eq_mul, mul_one] using hmul
  · simp only [Q, D, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_neg,
      Matrix.mul_one, Matrix.one_mul, neg_one_mul, mul_neg, mul_zero, add_zero, zero_add]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [hAs, two_smul]

private lemma two_ne_zero_mvPolynomial {σ : Type*} : (2 : MvPolynomial σ ℤ) ≠ 0 := fun h ↦ by
  have hv := congrArg (MvPolynomial.eval 0) h
  simp only [map_ofNat, map_zero] at hv; norm_num at hv

private theorem pfaffian_sq_even_generic (k : ℕ) :
    let S := MvPolynomial (Fin (2 * k) × Fin (2 * k)) ℤ
    let A₀ : Matrix (Fin (2 * k)) (Fin (2 * k)) S := genericAlt id
    A₀.pfaffian ^ 2 = A₀.det := by
  intro S A₀
  let Q : Matrix (Fin (2 * k) ⊕ Fin (2 * k)) (Fin (2 * k) ⊕ Fin (2 * k)) S :=
    fromBlocks 1 1 1 (-1)
  let D : Matrix (Fin (2 * k) ⊕ Fin (2 * k)) (Fin (2 * k) ⊕ Fin (2 * k)) S :=
    fromBlocks A₀ 0 0 (-A₀)
  have hAs : A₀ᵀ = -A₀ := genericAlt_transpose id
  have hAs' (i j : Fin (2 * k)) : A₀ j i = -A₀ i j := by
    simpa using congrArg (fun M : Matrix _ _ S ↦ M i j) hAs
  have hDs : Dᵀ = -D := Matrix.ext fun i j ↦ by
    rcases i with i | i <;> rcases j with j | j
    · simpa [D] using hAs' i j
    · simp [D]
    · simp [D]
    · simpa [D] using congrArg Neg.neg (hAs' i j)
  have hDd : ∀ i, D i i = 0 := fun i ↦ by
    rcases i with i | i <;>
      simp only [D, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.neg_apply, A₀, genericAlt_diag,
        neg_zero]
  obtain ⟨hQdet, hQDQ⟩ := fromBlocks_one_det_and_mul A₀ hAs
  have hcong := pfaffian_transpose_mul_mul (D.submatrix ofLex ofLex) (Q.submatrix ofLex ofLex)
    (Matrix.ext fun i j ↦ by
      simpa [submatrix_apply] using congrArg (fun M : Matrix _ _ S ↦ M (ofLex i) (ofLex j)) hDs)
    fun i ↦ hDd (ofLex i)
  rw [transpose_submatrix, submatrix_mul_equiv _ _ ofLex ofLex ofLex,
    submatrix_mul_equiv _ _ ofLex ofLex ofLex, hQDQ,
    det_submatrix_equiv_self ofLex, hQdet, pfaffian_fromBlocks_offDiagonal,
    pfaffian_fromBlocks_diagonal, show (-A₀ : Matrix _ _ S) = (-1 : S) • A₀ from
      Matrix.ext fun i j ↦ by simp,
    pfaffian_smul, Fintype.card_fin, show (2 * k) / 2 = k by omega, det_smul,
    Fintype.card_fin] at hcong
  have hsign : (-2 : S) ^ (2 * k) = (2 : S) ^ (2 * k) := by
    rw [show (-2 : S) = (-1) * 2 by ring, mul_pow, pow_mul, neg_one_sq, one_pow, one_mul]
  have hunit : (-1 : S) ^ (2 * k * (2 * k - 1) / 2) = (-1 : S) ^ k := by
    simpa using congrArg (Int.cast : ℤ → S) (neg_one_pow_two_mul_sub_one_div_two k)
  rw [hsign, hunit] at hcong
  have hfactor : ((2 : S) ^ (2 * k) * (-1 : S) ^ k) * A₀.pfaffian ^ 2 =
      ((2 : S) ^ (2 * k) * (-1 : S) ^ k) * A₀.det := by linear_combination -hcong
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ two_ne_zero_mvPolynomial)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hfactor

private theorem pfaffian_sq_fin {R : Type*} [CommRing R] (m : ℕ) (A : Matrix (Fin m) (Fin m) R)
    (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) : A.pfaffian ^ 2 = A.det := by
  let S := MvPolynomial (Fin m × Fin m) ℤ
  let A₀ : Matrix (Fin m) (Fin m) S := genericAlt id
  have hgen : A₀.pfaffian ^ 2 = A₀.det := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · have hm : m = 2 * k := by omega
      subst hm; exact pfaffian_sq_even_generic k
    · rw [pfaffian_eq_zero_of_odd_card _ (by simpa using hodd), zero_pow two_ne_zero]
      have hdet : A₀.det = -A₀.det := by
        conv_lhs => rw [← det_transpose A₀]
        rw [show A₀ᵀ = -A₀ from genericAlt_transpose id, det_neg, Fintype.card_fin]
        simp [Odd.neg_one_pow hodd]
      have h2 : (2 : S) * A₀.det = 0 := by linear_combination hdet
      exact ((mul_eq_zero.mp h2).resolve_left two_ne_zero_mvPolynomial).symm
  let φ : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p ↦ A p.1 p.2)
  have hAmap := genericAlt_map id (fun p ↦ A p.1 p.2) A hAs hAd fun _ _ _ ↦ rfl
  have hres := congrArg φ hgen
  rwa [map_pow, ← pfaffian_map, hAmap, RingHom.map_det, RingHom.mapMatrix_apply, hAmap] at hres

/-- **Cayley's theorem.** For an alternating matrix `A` (`Aᵀ = -A` with zero diagonal) over any
commutative ring, `A.pfaffian ^ 2 = A.det`. -/
theorem pfaffian_sq (A : Matrix α α R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) :
    A.pfaffian ^ 2 = A.det := by
  let e := Fintype.orderIsoFinOfCardEq α rfl
  rw [← pfaffian_submatrix_orderIso A e, ← det_submatrix_equiv_self e.toEquiv A]
  exact pfaffian_sq_fin (Fintype.card α) (A.submatrix e e)
    (by ext i j; simpa using congrArg (fun M : Matrix α α R ↦ M (e i) (e j)) hAs)
    fun i ↦ hAd (e i)

/-- An alternating matrix has a unit Pfaffian if and only if its determinant is a unit. -/
theorem isUnit_pfaffian_iff_isUnit_det (A : Matrix α α R) (hAs : Aᵀ = -A) (hAd : ∀ i, A i i = 0) :
    IsUnit A.pfaffian ↔ IsUnit A.det := by
  rw [← pfaffian_sq A hAs hAd, isUnit_pow_iff two_ne_zero]

/-- Over a reduced ring, an alternating matrix has nonzero Pfaffian if and only if its determinant
is nonzero. -/
theorem pfaffian_ne_zero_iff_det_ne_zero [IsReduced R] (A : Matrix α α R) (hAs : Aᵀ = -A)
    (hAd : ∀ i, A i i = 0) : A.pfaffian ≠ 0 ↔ A.det ≠ 0 := by
  simp_rw [← pfaffian_sq A hAs hAd, ne_eq, pow_eq_zero_iff two_ne_zero]

end Congruence

end Matrix
