/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.LinearAlgebra.Matrix.Polynomial.RightDivision
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.Data.Matrix.Block
import TauCeti.Algebra.BigOperators.Group.List

/-!
# Ordered products of monic linear matrix factors

For `X : Fin d → Matrix n n R`, `TauCeti.charmatrixProd X` is the ordered product
`(z I - X 0) ⋯ (z I - X (d - 1))`. We prove basic recursion, determinant, conjugation,
block-diagonal and diagonal identities, and establish multi-factor
uniqueness (`TauCeti.eq_of_charmatrixProd_eq`, `TauCeti.eq_of_charmatrixProd_eq_of_isAlgClosed`)
for prescribed characteristic polynomials in a fixed order, assuming pairwise coprimality
(or pairwise disjoint roots over an algebraically closed field).

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4 and Proposition 4.8.
-/

public section

open Polynomial Matrix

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
/-- A product of zero linear factors equals the identity matrix. -/
theorem charmatrixProd_eq_one_of_eq_zero {d : ℕ} (h : d = 0) (X : Fin d → Matrix n n R) :
    charmatrixProd X = 1 := by
  subst h
  exact charmatrixProd_zero X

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
  rw [charmatrixProd, List.ofFn_succ', List.prod_concat]
  simp [charmatrixProd]

/-- `charmatrixProd` turns concatenation `Fin.append` into matrix multiplication. -/
theorem charmatrixProd_append {d₁ d₂ : ℕ} (X : Fin d₁ → Matrix n n R)
    (Y : Fin d₂ → Matrix n n R) :
    charmatrixProd (Fin.append X Y) = charmatrixProd X * charmatrixProd Y := by
  simp only [charmatrixProd_def, List.ofFn_comp' (Fin.append X Y) Matrix.charmatrix,
    List.ofFn_fin_append, List.map_append, List.map_ofFn, List.prod_append, Function.comp_def]

/-- The determinant of `charmatrixProd X` is the product of the characteristic polynomials. -/
@[simp] theorem det_charmatrixProd {d : ℕ} (X : Fin d → Matrix n n R) :
    (charmatrixProd X).det = ∏ i : Fin d, (X i).charpoly := by
  rw [← Matrix.coe_detMonoidHom]
  unfold charmatrixProd
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp [Matrix.coe_detMonoidHom, Matrix.charpoly]

/-- The ordered product `charmatrixProd X` is a monic matrix polynomial. -/
theorem monic_matPolyEquiv_charmatrixProd {d : ℕ} (X : Fin d → Matrix n n R) :
    (matPolyEquiv (charmatrixProd X)).Monic := by
  induction d with
  | zero => simp [monic_one]
  | succ d ih =>
    rw [charmatrixProd_succ, map_mul, matPolyEquiv_charmatrix]
    exact (monic_X_sub_C _).mul (ih _)

/-- The ordered product of `d` monic linear matrix factors has degree `d`. -/
@[simp] theorem natDegree_matPolyEquiv_charmatrixProd [Nontrivial R] [Nonempty n] {d : ℕ}
    (X : Fin d → Matrix n n R) : (matPolyEquiv (charmatrixProd X)).natDegree = d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [charmatrixProd_succ, map_mul, matPolyEquiv_charmatrix,
      (monic_X_sub_C _).natDegree_mul (monic_matPolyEquiv_charmatrixProd _), natDegree_X_sub_C,
      ih, add_comm]

/-- Simultaneous conjugation by an invertible matrix conjugates `charmatrixProd X`. -/
theorem charmatrixProd_units_conj {d : ℕ} (G : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) :
    charmatrixProd (fun i ↦ (G : Matrix n n R) * X i * (↑G⁻¹ : Matrix n n R)) =
      (G : Matrix n n R).map C * charmatrixProd X * (↑G⁻¹ : Matrix n n R).map C := by
  let g := ConjAct.toConjAct (Matrix.GeneralLinearGroup.map C G)
  have hsmul (M : Matrix n n R[X]) :
      g • M = (G : Matrix n n R).map C * M * (↑G⁻¹ : Matrix n n R).map C := by
    simp only [g, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv,
      Matrix.GeneralLinearGroup.val_map_apply]
  rw [← hsmul]
  unfold charmatrixProd
  rw [List.smul_prod', List.map_ofFn]
  congr 2
  funext i
  rw [Function.comp_apply, hsmul]
  exact charmatrix_units_conj G (X i)

/-- Scaling both the factors and the indeterminate extracts one scalar per factor,
even when the scalar is not invertible. -/
theorem charmatrixProd_smul_map_comp_C_mul_X {d : ℕ} (X : Fin d → Matrix n n R) (c : R) :
    (Polynomial.compRingHom (C c * Polynomial.X)).mapMatrix
      (charmatrixProd (fun i ↦ c • X i)) = C (c ^ d) • charmatrixProd X := by
  rw [charmatrixProd_def, charmatrixProd_def, map_list_prod, List.map_ofFn, map_pow]
  simpa only [List.length_ofFn, List.map_ofFn, Function.comp_def,
    Matrix.charmatrix_smul_map_comp_C_mul_X] using
    (List.smul_prod (List.ofFn fun i ↦ (X i).charmatrix) (C c)).symm

/-- Rescaling the indeterminate by `q⁻¹` gives the product of the scaled linear factors
after restoring the monic leading coefficient. -/
theorem _root_.Units.charmatrixProd_map_comp_C_mul_X {d : ℕ} (q : Rˣ)
    (X : Fin d → Matrix n n R) :
    ((q : R) ^ d) • (charmatrixProd X).map
      (Polynomial.compRingHom (C ((q⁻¹ : Rˣ) : R) * Polynomial.X)) =
      charmatrixProd (fun i ↦ (q : R) • X i) := by
  have h := charmatrixProd_smul_map_comp_C_mul_X (fun i ↦ (q : R) • X i) ((q⁻¹ : Rˣ) : R)
  simp only [smul_smul, Units.inv_mul, one_smul] at h
  rw [← RingHom.mapMatrix_apply, h, ← smul_assoc, Polynomial.smul_eq_C_mul]
  simp [← C_mul, ← mul_pow]

/-- The ordered product of block-diagonal linear factors is block diagonal. -/
theorem charmatrixProd_fromBlocks {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Fin d → Matrix n n R) (Y : Fin d → Matrix m m R) :
    charmatrixProd (fun i ↦ fromBlocks (X i) 0 0 (Y i)) =
      fromBlocks (charmatrixProd X) 0 0 (charmatrixProd Y) := by
  have h := map_list_prod (Matrix.fromBlocksRingHom n m R[X])
    (List.ofFn fun i ↦ ((X i).charmatrix, (Y i).charmatrix))
  simpa only [charmatrixProd_def, Matrix.fromBlocksRingHom_apply, Prod.fst_list_prod,
    Prod.snd_list_prod, List.map_ofFn, Function.comp_def, charmatrix_fromBlocks,
    Matrix.map_zero _ C_0, neg_zero] using h.symm

/-- The ordered product of diagonal linear factors is diagonal with entrywise products. -/
@[simp]
theorem charmatrixProd_diagonal {d : ℕ} (a : Fin d → n → R) :
    charmatrixProd (fun i ↦ diagonal (a i)) =
      diagonal fun k ↦ ∏ i : Fin d, (X - C (a i k)) := by
  let f (i : Fin d) (k : n) := X - C (a i k)
  have he : (fun k ↦ ∏ i : Fin d, (X - C (a i k))) = (List.ofFn f).prod := by
    rw [List.prod_ofFn]
    exact funext fun k ↦ (Finset.prod_apply k Finset.univ f).symm
  rw [he]
  rw [← Matrix.diagonalRingHom_apply]
  rw [map_list_prod, List.map_ofFn, charmatrixProd]
  congr 2
  funext i
  rw [Function.comp_apply, Matrix.diagonalRingHom_apply]
  exact charmatrix_diagonal (a i)

/-- Two ordered factorizations of the same matrix polynomial with matching pairwise coprime
characteristic polynomials agree factor by factor. -/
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
    obtain ⟨hlast, hprod'⟩ := eq_of_mul_charmatrix_eq_of_isCoprime hprod_succ hcop_last
    have hrest : X' = Y' :=
      ih hprod' (fun i ↦ hchar i.castSucc) (fun i j hij ↦ hcop (Fin.castSucc_inj.ne.mpr hij))
    funext i; exact Fin.lastCases hlast (fun j ↦ congrFun hrest j) i

end CommRing

section IsAlgClosed
variable {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]

/-- Over an algebraically closed field, pairwise disjoint eigenvalue spectra guarantee uniqueness
of an ordered factorization of a fixed matrix polynomial with prescribed characteristic
polynomials. -/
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
