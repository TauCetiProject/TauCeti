/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Data.Fin.Sum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.GroupTheory.Perm.Inversion

/-!
# The volume normalization of complex top forms

The determinant with rows `dz₁, …, dzₙ, d(conj z₁), …, d(conj zₙ)` becomes the real
coordinate volume determinant in the complex orientation after multiplication by
`I ^ (n * n) / 2 ^ n`. The complex orientation lists the coordinates in the order
`x₁, y₁, …, xₙ, yₙ`. This is the linear coordinate calculation for the positivity
of the Faltings metric on holomorphic top forms.

See Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern* (1983),
§2, p. 351, Bemerkung d), for the integral. In the grouped order of the
holomorphic and conjugate factors, the normalization includes the sign of the
shuffle from grouped to interleaved real coordinates.
-/

public section

open Complex
open scoped ComplexConjugate

namespace Matrix

/-- Replacing grouped real and imaginary rows by the complex rows and their conjugates
multiplies the determinant by `(-2 * I) ^ card ι`. -/
theorem det_complex_conj_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι (ι ⊕ ι) ℂ) :
    (Matrix.of (Sum.elim A (A.map conj))).det =
      (-2 * I) ^ Fintype.card ι *
        ((Matrix.of (Sum.elim (A.map re) (A.map im))).det : ℂ) := by
  let B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.of (Sum.elim (A.map re) (A.map im))
  let C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    Matrix.fromBlocks 1 (I • 1) 1 ((-I) • 1)
  have hmul : Matrix.of (Sum.elim A (A.map conj)) = C * B.map ofReal := by
    ext (i | i) j
    · have hj : A i j = (A i j).re + I * (A i j).im :=
        (Complex.re_add_im (A i j)).symm.trans (by rw [mul_comm])
      simpa [C, B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Sum.elim] using hj
    · simpa [C, B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, smul_ite, Sum.elim,
        sub_eq_add_neg, mul_comm] using (congrArg conj (Complex.re_add_im (A i j))).symm
  have hdet : C.det = (-2 * I) ^ Fintype.card ι := by
    have hscalar : -I - I = -2 * I := by ring
    dsimp only [C]
    rw [Matrix.det_fromBlocks_one₁₁, Matrix.one_mul, ← sub_smul, Matrix.det_smul, Matrix.det_one,
      mul_one, hscalar]
  rw [hmul, Matrix.det_mul, hdet]
  exact congrArg _ (Complex.ofRealHom.map_det B).symm

private theorem complexVolume_factor (n : ℕ) :
    I ^ (n * n) / (2 : ℂ) ^ n * (-2 * I) ^ n = (-1 : ℂ) ^ n.choose 2 := by
  have h : n * n = n + 2 * n.choose 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : (n + 1).choose 2 = n.choose 2 + n := by
        simpa only [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ n 1
      rw [hc]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
  rw [h, pow_add, pow_mul, I_sq]
  calc
    _ = (-1 : ℂ) ^ n.choose 2 * ((I * (-2 * I)) ^ n / (2 : ℂ) ^ n) := by
      rw [mul_pow]
      ring
    _ = _ := by
      rw [show I * (-2 * I) = 2 by linear_combination -2 * I_sq]
      simp

/-- The normalized determinant of the holomorphic rows followed by their conjugates is the
real volume determinant, with consecutive real and imaginary rows for each coordinate. The
columns are the vectors on which the top form is evaluated. -/
theorem det_complex_conj_rows_normalized {n : ℕ} (A : Matrix (Fin n) (Fin (n + n)) ℂ) :
    I ^ (n * n) / (2 : ℂ) ^ n *
      (Matrix.of fun i j ↦ Sum.elim A (A.map conj) (finSumFinEquiv.symm i) j).det =
    ((Matrix.of fun i j ↦ Sum.elim (A.map re) (A.map im)
        ((TauCeti.finSumFinEquivInterleave n).symm i) j).det : ℂ) := by
  let A' : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ := A.submatrix id finSumFinEquiv
  let R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.of (Sum.elim (A'.map re) (A'.map im))
  let H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.of (Sum.elim A' (A'.map conj))
  have hH : Matrix.of (fun i j ↦ Sum.elim A (A.map conj) (finSumFinEquiv.symm i) j) =
      H.reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    rcases h : finSumFinEquiv.symm i with k | k <;> simp [H, A', h, Sum.elim]
  let σ : Equiv.Perm (Fin (n + n)) :=
    finSumFinEquiv.symm.trans (TauCeti.finSumFinEquivInterleave n)
  have hR : Matrix.of (fun i j ↦ Sum.elim (A.map re) (A.map im)
      ((TauCeti.finSumFinEquivInterleave n).symm i) j) =
      (R.reindex finSumFinEquiv finSumFinEquiv).submatrix σ.symm id := by
    ext i j
    have hi : finSumFinEquiv.symm (σ.symm i) =
        (TauCeti.finSumFinEquivInterleave n).symm i := by simp [σ]
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.reindex_apply, id_eq, hi]
    rcases (TauCeti.finSumFinEquivInterleave n).symm i with k | k <;>
      simp [R, A', Sum.elim]
  rw [hH, hR, Matrix.det_permute, Equiv.Perm.sign_symm, Matrix.det_reindex_self,
    Matrix.det_reindex_self, det_complex_conj_rows A', Fintype.card_fin,
    ← mul_assoc, complexVolume_factor]
  have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ n.choose 2 :=
    TauCeti.sign_finSumFinEquivInterleave n
  rw [hsign]
  push_cast
  rfl

end Matrix
