/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.LinearAlgebra.Matrix.Polynomial.RightDivision
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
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
  rw [charmatrixProd_def, charmatrixProd_def, charmatrixProd_def, ← List.prod_append]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with h
  · exact congrArg Matrix.charmatrix (Fin.append_left X Y ⟨i, h⟩)
  · have := Fin.append_right X Y ⟨i - d₁, by simp at hi₂; omega⟩
    have hi : (⟨i, by simp at hi₁; omega⟩ : Fin (d₁ + d₂)) =
        Fin.natAdd d₁ ⟨i - d₁, by simp at hi₂; omega⟩ := by
      ext; simp; omega
    simpa only [hi] using congrArg Matrix.charmatrix this

/-- The determinant of `charmatrixProd X` is the product of the characteristic polynomials. -/
@[simp] theorem det_charmatrixProd {d : ℕ} (X : Fin d → Matrix n n R) :
    (charmatrixProd X).det = ∏ i : Fin d, (X i).charpoly := by
  rw [← Matrix.coe_detMonoidHom]
  unfold charmatrixProd
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp [Matrix.coe_detMonoidHom, Matrix.charpoly]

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

/-- Rescaling the indeterminate by `q⁻¹` and conjugating by `L` transforms `charmatrixProd X`
into `charmatrixProd` of the twisted matrices. -/
theorem charmatrixProd_map_comp_C_mul_X {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) :
    ((q : R) ^ d) • ((L : Matrix n n R).map C *
        (charmatrixProd X).map (Polynomial.compRingHom (C ((q⁻¹ : Rˣ) : R) * Polynomial.X)) *
        (↑L⁻¹ : Matrix n n R).map C) =
      charmatrixProd fun i ↦ (q : R) • ((L : Matrix n n R) * X i * (↑L⁻¹ : Matrix n n R)) := by
  let φ := Polynomial.compRingHom (C ((q⁻¹ : Rˣ) : R) * (Polynomial.X : R[X]))
  have hsingle (M : Matrix n n R) : (q : R) • M.charmatrix.map φ = ((q : R) • M).charmatrix := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [φ, Matrix.smul_apply, Matrix.map_apply, charmatrix_apply_eq, map_sub,
        Polynomial.coe_compRingHom_apply, Polynomial.X_comp, Polynomial.C_comp, smul_sub,
        Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, Units.mul_inv,
        Polynomial.C_1, one_mul, smul_eq_mul]
    · simp only [φ, Matrix.smul_apply, Matrix.map_apply, charmatrix_apply_ne _ _ _ hij, map_neg,
        Polynomial.coe_compRingHom_apply, Polynomial.C_comp, smul_neg,
        Polynomial.smul_eq_C_mul, ← Polynomial.C_mul, smul_eq_mul]
  have hscale : ∀ {k : ℕ} (Y : Fin k → Matrix n n R),
      ((q : R) ^ k) • (charmatrixProd Y).map φ = charmatrixProd (fun i ↦ (q : R) • Y i) := by
    intro k Y
    induction k with
    | zero =>
      simp only [pow_zero, one_smul, charmatrixProd_zero]
      exact Matrix.map_one φ (map_zero φ) (map_one φ)
    | succ k ih =>
      have hmul : (charmatrixProd Y).map φ =
          (Y 0).charmatrix.map φ * (charmatrixProd (Y ∘ Fin.succ)).map φ := by
        rw [charmatrixProd_succ]
        change φ.mapMatrix ((Y 0).charmatrix * charmatrixProd (Y ∘ Fin.succ)) = _
        rw [map_mul]; rfl
      rw [pow_succ', hmul, charmatrixProd_succ, ← smul_mul_smul_comm, hsingle, ih]; rfl
  have hconj := charmatrixProd_units_conj L (fun i ↦ (q : R) • X i)
  have hterm : (fun i ↦ (L : Matrix n n R) * ((q : R) • X i) * (↑L⁻¹ : Matrix n n R)) =
      fun i ↦ (q : R) • ((L : Matrix n n R) * X i * (↑L⁻¹ : Matrix n n R)) := by
    funext i; simp
  rw [hterm] at hconj
  rw [hconj, ← hscale X, Matrix.mul_smul, Matrix.smul_mul]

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
