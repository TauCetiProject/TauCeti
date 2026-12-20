/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.LinearAlgebra.Matrix.Polynomial.RightDivision
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Matrix.Charpoly.Sylvester

/-!
# Ordered products of monic linear matrix factors

For `X : Fin d → Matrix n n R`, `TauCeti.charmatrixProd X` is the ordered product
`(z I - X 0) ⋯ (z I - X (d - 1))`. We prove basic recursion, determinant, conjugation,
block-diagonal, diagonal, and adjacent-replacement identities, and establish multi-factor
uniqueness (`TauCeti.eq_of_charmatrixProd_eq`, `TauCeti.eq_of_charmatrixProd_eq_of_isAlgClosed`)
when the characteristic polynomials are pairwise coprime (or have pairwise disjoint roots over an
algebraically closed field).

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4 and Proposition 4.8.
-/

public section

open Polynomial Matrix TauCeti.BraidGroup

namespace TauCeti

section CommRing
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The ordered product `(z I - X 0) * ⋯ * (z I - X (d - 1))` of monic linear matrix factors. -/
noncomputable def charmatrixProd {d : ℕ} (X : Fin d → Matrix n n R) : Matrix n n R[X] :=
  (List.ofFn fun i ↦ (X i).charmatrix).prod

/-- Unfolding lemma for `charmatrixProd`. -/
theorem charmatrixProd_def {d : ℕ} (X : Fin d → Matrix n n R) :
    charmatrixProd X = (List.ofFn fun i ↦ (X i).charmatrix).prod := (rfl)

@[simp] theorem charmatrixProd_zero (X : Fin 0 → Matrix n n R) : charmatrixProd X = 1 := by
  simp [charmatrixProd]
@[simp] theorem charmatrixProd_one (X : Fin 1 → Matrix n n R) :
    charmatrixProd X = (X 0).charmatrix := by simp [charmatrixProd]
theorem charmatrixProd_two (X : Fin 2 → Matrix n n R) :
    charmatrixProd X = (X 0).charmatrix * (X 1).charmatrix := by
  simp [charmatrixProd, List.ofFn_succ]
theorem charmatrixProd_succ {d : ℕ} (X : Fin (d + 1) → Matrix n n R) :
    charmatrixProd X = (X 0).charmatrix * charmatrixProd (X ∘ Fin.succ) := by
  simp [charmatrixProd, List.ofFn_succ]
theorem charmatrixProd_succ_last {d : ℕ} (X : Fin (d + 1) → Matrix n n R) :
    charmatrixProd X = charmatrixProd (X ∘ Fin.castSucc) * (X (Fin.last d)).charmatrix := by
  rw [charmatrixProd, List.ofFn_succ', List.prod_concat]; rfl

/-- The determinant of `charmatrixProd X` is the product of the characteristic polynomials. -/
@[simp] theorem det_charmatrixProd {d : ℕ} (X : Fin d → Matrix n n R) :
    (charmatrixProd X).det = ∏ i : Fin d, (X i).charpoly := by
  induction d with
  | zero => simp
  | succ d ih => rw [charmatrixProd_succ, det_mul, ih, Fin.prod_univ_succ]; rfl

private theorem charmatrix_units_conj (G : (Matrix n n R)ˣ) (M : Matrix n n R) :
    ((G : Matrix n n R) * M * (↑G⁻¹ : Matrix n n R)).charmatrix =
      (G : Matrix n n R).map C * M.charmatrix * (↑G⁻¹ : Matrix n n R).map C := by
  have h1 : (G : Matrix n n R).map C * (↑G⁻¹ : Matrix n n R).map C = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one C (map_zero C) (map_one C)]
  calc ((G : Matrix n n R) * M * (↑G⁻¹ : Matrix n n R)).charmatrix
      = scalar n X - (G : Matrix n n R).map C * M.map C * (↑G⁻¹ : Matrix n n R).map C := by
        simp [charmatrix, Matrix.map_mul, RingHom.mapMatrix_apply]
    _ = (G : Matrix n n R).map C * scalar n X * (↑G⁻¹ : Matrix n n R).map C -
          (G : Matrix n n R).map C * M.map C * (↑G⁻¹ : Matrix n n R).map C := by
        rw [← (Matrix.scalar_commute X (Commute.all _) _).eq, mul_assoc (scalar n X), h1, mul_one]
    _ = (G : Matrix n n R).map C * M.charmatrix * (↑G⁻¹ : Matrix n n R).map C := by
        simp [charmatrix, mul_sub, sub_mul, RingHom.mapMatrix_apply]

/-- Simultaneous conjugation by an invertible matrix conjugates `charmatrixProd X`. -/
theorem charmatrixProd_units_conj {d : ℕ} (G : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) :
    charmatrixProd (fun i ↦ (G : Matrix n n R) * X i * (↑G⁻¹ : Matrix n n R)) =
      (G : Matrix n n R).map C * charmatrixProd X * (↑G⁻¹ : Matrix n n R).map C := by
  have hinv : (↑G⁻¹ : Matrix n n R).map C * (G : Matrix n n R).map C = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one C (map_zero C) (map_one C)]
  have hmul : (G : Matrix n n R).map C * (↑G⁻¹ : Matrix n n R).map C = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one C (map_zero C) (map_one C)]
  induction d with
  | zero => rw [charmatrixProd_zero, charmatrixProd_zero, Matrix.mul_one, hmul]
  | succ d ih =>
    rw [charmatrixProd_succ, charmatrixProd_succ, charmatrix_units_conj]
    have hcomp := ih (X ∘ Fin.succ)
    simp only [Function.comp_def] at hcomp ⊢
    rw [hcomp]
    simp only [mul_assoc, ← mul_assoc ((↑G⁻¹ : Matrix n n R).map C) ((G : Matrix n n R).map C),
      hinv, one_mul]

/-- The ordered product of block-diagonal linear factors is block diagonal. -/
theorem charmatrixProd_fromBlocks {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Fin d → Matrix n n R) (Y : Fin d → Matrix m m R) :
    charmatrixProd (fun i ↦ fromBlocks (X i) 0 0 (Y i)) =
      fromBlocks (charmatrixProd X) 0 0 (charmatrixProd Y) := by
  induction d with
  | zero => simp [fromBlocks_one]
  | succ d ih =>
    rw [charmatrixProd_succ, charmatrixProd_succ, charmatrixProd_succ, charmatrix_fromBlocks,
      Matrix.map_zero _ C_0, neg_zero]
    have hcomp := ih (X ∘ Fin.succ) (Y ∘ Fin.succ)
    simp only [Function.comp_def] at hcomp ⊢
    rw [hcomp, fromBlocks_multiply]; simp

/-- The ordered product of diagonal linear factors is diagonal with entrywise products. -/
theorem charmatrixProd_diagonal {d : ℕ} (a : Fin d → n → R) :
    charmatrixProd (fun i ↦ diagonal (a i)) =
      diagonal fun k ↦ ∏ i : Fin d, (X - C (a i k)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [charmatrixProd_succ, charmatrix_diagonal]
    have hcomp := ih (a ∘ Fin.succ)
    simp only [Function.comp_def] at hcomp ⊢
    rw [hcomp, diagonal_mul_diagonal]
    congr 1; funext k; exact (Fin.prod_univ_succ fun i ↦ X - C (a i k)).symm

private theorem list_ofFn_split_two {α : Type*} {d : ℕ} (f : Fin d → α) (i : Fin (d - 1)) :
    List.ofFn f = (List.ofFn f).take i.val ++ [f (strand i), f (strandSucc i)] ++
      (List.ofFn f).drop (i.val + 2) := by
  have hi : i.val + 1 < d := by have := i.isLt; omega
  have htake : (List.ofFn f).take (i.val + 2) =
      (List.ofFn f).take i.val ++ [f (strand i), f (strandSucc i)] := by
    rw [Nat.add_succ, List.take_add_one, List.take_add_one]
    simp [List.getElem?_eq_getElem (by simp; omega : i.val < (List.ofFn f).length),
      List.getElem?_eq_getElem (by simp; omega : i.val + 1 < (List.ofFn f).length),
      mk_eq_strand i, mk_eq_strandSucc i, List.append_assoc]
  rw [← htake, List.take_append_drop]

/-- Replacing an adjacent pair with one having the same product preserves `charmatrixProd`. -/
theorem charmatrixProd_eq_of_eq_except_adj {d : ℕ} {X Y : Fin d → Matrix n n R}
    (i : Fin (d - 1)) (hrest : ∀ k, k ≠ strand i → k ≠ strandSucc i → X k = Y k)
    (hadj : (X (strand i)).charmatrix * (X (strandSucc i)).charmatrix =
      (Y (strand i)).charmatrix * (Y (strandSucc i)).charmatrix) :
    charmatrixProd X = charmatrixProd Y := by
  have htake : (List.ofFn fun k ↦ (X k).charmatrix).take i.val =
      (List.ofFn fun k ↦ (Y k).charmatrix).take i.val := by
    apply List.ext_getElem (by simp)
    intro j hj1 _
    have hji : j < i.val := by
      simp only [List.length_take, List.length_ofFn, lt_min_iff] at hj1; exact hj1.1
    simp only [List.getElem_take, List.getElem_ofFn]
    rw [hrest ⟨j, by have := i.isLt; omega⟩ (by simp [Fin.ext_iff, val_strand]; omega)
      (by simp [Fin.ext_iff, val_strandSucc]; omega)]
  have hdrop : (List.ofFn fun k ↦ (X k).charmatrix).drop (i.val + 2) =
      (List.ofFn fun k ↦ (Y k).charmatrix).drop (i.val + 2) := by
    apply List.ext_getElem (by simp)
    intro j hj1 _
    simp only [List.getElem_drop, List.getElem_ofFn]
    rw [hrest ⟨i.val + 2 + j, by simp only [List.length_drop, List.length_ofFn] at hj1; omega⟩
      (by simp [Fin.ext_iff, val_strand]; omega) (by simp [Fin.ext_iff, val_strandSucc]; omega)]
  rw [charmatrixProd, charmatrixProd, list_ofFn_split_two (fun k ↦ (X k).charmatrix) i,
    list_ofFn_split_two (fun k ↦ (Y k).charmatrix) i, htake, hdrop]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, hadj]

/-- **Multi-factor uniqueness.** Two ordered products of monic linear matrix factors with the
same product and matching pairwise coprime characteristic polynomials coincide. -/
theorem eq_of_charmatrixProd_eq {d : ℕ} {X Y : Fin d → Matrix n n R}
    (hprod : charmatrixProd X = charmatrixProd Y)
    (hchar : ∀ i, (X i).charpoly = (Y i).charpoly)
    (hcop : Pairwise fun i j ↦ IsCoprime (X i).charpoly (X j).charpoly) : X = Y := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    let X' := X ∘ Fin.castSucc
    let Y' := Y ∘ Fin.castSucc
    have hprod_succ : charmatrixProd X' * (X (Fin.last d)).charmatrix =
        charmatrixProd Y' * (Y (Fin.last d)).charmatrix := by
      simpa only [charmatrixProd_succ_last] using hprod
    have hcop_last : IsCoprime (charmatrixProd X').det (Y (Fin.last d)).charpoly := by
      rw [det_charmatrixProd, ← hchar (Fin.last d)]
      exact IsCoprime.prod_left fun i _ ↦ hcop (Fin.castSucc_lt_last i).ne
    have hunit : IsUnit (aeval (Y (Fin.last d)) (charmatrixProd X').det) :=
      isUnit_aeval_of_isCoprime (aeval_self_charpoly (Y (Fin.last d))) hcop_last.symm
    have hmul : (charmatrixProd X').det • (X (Fin.last d)).charmatrix =
        ((charmatrixProd X').adjugate * charmatrixProd Y') * (Y (Fin.last d)).charmatrix := by
      have := congrArg (fun M ↦ (charmatrixProd X').adjugate * M) hprod_succ
      simpa only [← mul_assoc, adjugate_mul, ← smul_eq_mul_diagonal,
        Matrix.smul_mul, Matrix.one_mul] using this
    have hzero : (Y (Fin.last d) - X (Fin.last d)) *
        aeval (Y (Fin.last d)) (charmatrixProd X').det = 0 := by
      have := congrArg (fun M ↦ M.evalRight (Y (Fin.last d))) hmul
      simpa only [evalRight_smul, evalRight_charmatrix, evalRight_mul_charmatrix_self] using this
    have hlast : X (Fin.last d) = Y (Fin.last d) := by
      obtain ⟨u, hu⟩ := hunit
      have := congrArg (· * (↑u⁻¹ : Matrix n n R)) hzero
      rw [← hu, mul_assoc, Units.mul_inv, mul_one, zero_mul] at this
      exact (sub_eq_zero.mp this).symm
    have hprod' : charmatrixProd X' = charmatrixProd Y' := by
      have := congrArg (fun M ↦ M.divByCharmatrixRight (Y (Fin.last d))) (hlast ▸ hprod_succ)
      simpa only [mul_divByCharmatrixRight_cancel] using this
    have hrest : X' = Y' :=
      ih hprod' (fun i ↦ hchar i.castSucc) (fun i j hij ↦ hcop (Fin.castSucc_inj.ne.mpr hij))
    funext i; exact Fin.lastCases hlast (fun j ↦ congrFun hrest j) i

end CommRing

section IsAlgClosed
variable {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]

/-- Over an algebraically closed field, pairwise disjoint eigenvalue spectra guarantee uniqueness
of an ordered product of monic linear matrix factors with prescribed characteristic polynomials. -/
theorem eq_of_charmatrixProd_eq_of_isAlgClosed {d : ℕ} {X Y : Fin d → Matrix n n K}
    (hprod : charmatrixProd X = charmatrixProd Y)
    (hchar : ∀ i, (X i).charpoly = (Y i).charpoly)
    (hdisj : Pairwise fun i j ↦ ∀ a, (X i).charpoly.IsRoot a → ¬ (X j).charpoly.IsRoot a) :
    X = Y :=
  eq_of_charmatrixProd_eq hprod hchar fun i j hij ↦
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun a ↦ by
      simpa [or_iff_not_imp_left] using hdisj hij a

end IsAlgClosed

end TauCeti
