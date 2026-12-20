/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Triangular
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Single-step discrete Schlesinger transformations

For `q : Kˣ`, an invertible leading coefficient `L : (Matrix n n K)ˣ`, and a factor tuple
`C : Fin d → Matrix n n K`, we define the matrix twist `X ↦ q L X L⁻¹` (`TauCeti.twistMat`), the
twisted periodic sequence `Q_{j + d} = q L Q_j L⁻¹` (`TauCeti.twistedSeq`), its length-`d` windows
(`TauCeti.twistedWindow`), the shifted product `TauCeti.shiftedProd`, and the single-step rational
Schlesinger transformation `TauCeti.schlesingerStep` together with its inverse
`TauCeti.schlesingerStepInv` and polynomial presentations.

We prove the mutual inverse laws, the shifted-product step equations, the characteristic-polynomial
shift formulas, uniqueness from the step equation under coprime spectra, simultaneous-conjugation
compatibility, and preservation of upper triangularity (using
`TauCeti.LinearAlgebra.Matrix.LinearFactor.Triangular`).

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), §4(a)–(c), Proposition 4.8, Theorem 4.9, and Remark 4.14.
-/

public section

open Polynomial Matrix TauCeti.BraidGroup Fin List

namespace TauCeti

section Twist
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The matrix twist `X ↦ q • (L * X * L⁻¹)`. -/
def twistMat (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Matrix n n R) : Matrix n n R :=
  (q : R) • ((L : Matrix n n R) * X * (↑L⁻¹ : Matrix n n R))

theorem twistMat_def (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Matrix n n R) :
    twistMat q L X = (q : R) • ((L : Matrix n n R) * X * (↑L⁻¹ : Matrix n n R)) := (rfl)

@[simp] theorem twistMat_one_one (X : Matrix n n R) : twistMat 1 1 X = X := by simp [twistMat]

theorem twistMat_twistMat (q₁ q₂ : Rˣ) (L₁ L₂ : (Matrix n n R)ˣ) (X : Matrix n n R) :
    twistMat q₁ L₁ (twistMat q₂ L₂ X) = twistMat (q₁ * q₂) (L₁ * L₂) X := by
  simp [twistMat, smul_smul, mul_assoc]
@[simp] theorem twistMat_inv_left (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Matrix n n R) :
    twistMat q⁻¹ L⁻¹ (twistMat q L X) = X := by simp [twistMat_twistMat]
@[simp] theorem twistMat_inv_right (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Matrix n n R) :
    twistMat q L (twistMat q⁻¹ L⁻¹ X) = X := by simp [twistMat_twistMat]

theorem charpoly_twistMat (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Matrix n n R) :
    (twistMat q L X).charpoly = X.charpoly.scaleRoots (q : R) := by
  rw [twistMat, charpoly_smul_eq_scaleRoots, coe_units_inv, charpoly_units_conj L X]

theorem twistMat_units_conj (G : (Matrix n n R)ˣ) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Matrix n n R) :
    (G : Matrix n n R) * twistMat q L X * (↑G⁻¹ : Matrix n n R) =
      twistMat q (G * L * G⁻¹) ((G : Matrix n n R) * X * (↑G⁻¹ : Matrix n n R)) := by
  simp [twistMat, mul_assoc]

theorem blockTriangular_twistMat {α : Type*} [LinearOrder α] {r : n → α} {q : Rˣ}
    {L : (Matrix n n R)ˣ} {X : Matrix n n R} (hL : (L : Matrix n n R).BlockTriangular r)
    (hLinv : (↑L⁻¹ : Matrix n n R).BlockTriangular r) (hX : X.BlockTriangular r) :
    (twistMat q L X).BlockTriangular r :=
  fun _ _ hij ↦ by simp only [twistMat, Matrix.smul_apply, ((hL.mul hX).mul hLinv) hij, smul_zero]

theorem twistMat_diag_of_blockTriangular {α : Type*} [LinearOrder α] {r : n → α}
    (hr : Function.Injective r) {q : Rˣ} {L : (Matrix n n R)ˣ} {X : Matrix n n R}
    (hL : (L : Matrix n n R).BlockTriangular r)
    (hLinv : (↑L⁻¹ : Matrix n n R).BlockTriangular r) (hX : X.BlockTriangular r) (i : n) :
    twistMat q L X i i = (q : R) * X i i := by
  have h1 := congrFun (BlockTriangular.diag_mul hr (hL.mul hX) hLinv) i
  have h2 := congrFun (BlockTriangular.diag_mul hr hL hX) i
  have hinv := congrFun (BlockTriangular.diag_mul hr hL hLinv) i
  simp only [Pi.mul_apply, diag_apply] at h1 h2 hinv
  rw [Units.mul_inv, one_apply_eq] at hinv
  rw [twistMat, Matrix.smul_apply, smul_eq_mul, h1, h2, mul_right_comm, ← hinv, one_mul]

end Twist

section TwistedSeq
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private theorem emod_toNat_lt {d : ℕ} (hd : 0 < d) (a : ℤ) : (a % d).toNat < d := by
  have hd' : (0 : ℤ) < d := Nat.cast_pos.mpr hd
  have := Int.emod_nonneg a hd'.ne'; have := Int.emod_lt_of_pos a hd'; omega

/-- Cyclic index permutation `r ↦ (a + r) mod d` on `Fin d` (identity for `d = 0`). -/
def shiftFin (d : ℕ) (a : ℤ) : Equiv.Perm (Fin d) :=
  if h : 0 < d then
    { toFun := fun r ↦ ⟨((a + r) % d).toNat, emod_toNat_lt h _⟩
      invFun := fun j ↦ ⟨(((j : ℤ) - a) % d).toNat, emod_toNat_lt h _⟩
      left_inv := fun r ↦ Fin.ext <| by
        have hd : (0 : ℤ) < d := Nat.cast_pos.mpr h
        dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne'), Int.sub_emod,
          Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr r.isLt), Int.toNat_natCast]
      right_inv := fun j ↦ Fin.ext <| by
        have hd : (0 : ℤ) < d := Nat.cast_pos.mpr h
        dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne'), Int.add_emod,
          Int.emod_emod, ← Int.add_emod, add_sub_cancel,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt), Int.toNat_natCast] }
  else 1

private theorem shiftFin_val_eq_emod {d : ℕ} (hd : 0 < d) (a : ℤ) (r : Fin d) :
    (shiftFin d a r : ℤ) = (a + r) % d := by
  simp only [shiftFin, hd, ↓reduceDIte, Equiv.coe_fn_mk]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_pos.mpr hd).ne')

/-- The `d`-twisted periodic sequence extending `C` by `Q_{j + d} = q L Q_j L⁻¹`. -/
def twistedSeq {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (C : Fin d → Matrix n n R) (j : ℤ) :
    Matrix n n R :=
  if h : 0 < d then twistMat (q ^ (j / d)) (L ^ (j / d)) (C ⟨(j % d).toNat, emod_toNat_lt h j⟩)
  else 0

theorem twistedSeq_add_nat {d : ℕ} (hd : 0 < d) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (C : Fin d → Matrix n n R) (j : ℤ) :
    twistedSeq q L C (j + d) = twistMat q L (twistedSeq q L C j) := by
  have hdiv : (j + d) / d = 1 + j / d := by
    rw [show j + (d : ℤ) = j + 1 * d by ring,
      Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.mpr hd.ne'), add_comm]
  simp only [twistedSeq, hd, ↓reduceDIte, hdiv, Int.add_emod_right, zpow_add, zpow_one,
    twistMat_twistMat]

theorem twistedSeq_sub_nat {d : ℕ} (hd : 0 < d) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (C : Fin d → Matrix n n R) (j : ℤ) :
    twistedSeq q L C (j - d) = twistMat q⁻¹ L⁻¹ (twistedSeq q L C j) := by
  have h := twistedSeq_add_nat hd q L C (j - d); rw [sub_add_cancel] at h; rw [h, twistMat_inv_left]

@[simp] theorem twistedSeq_fin {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (C : Fin d → Matrix n n R)
    (i : Fin d) : twistedSeq q L C (i : ℤ) = C i := by
  have hi : (i : ℤ) < d := Nat.cast_lt.mpr i.isLt
  simp [twistedSeq, i.pos, Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hi,
    Int.emod_eq_of_lt (Nat.cast_nonneg _) hi]

/-- The length-`d` window `r ↦ twistedSeq q L C (a + r)`. -/
def twistedWindow {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ) (C : Fin d → Matrix n n R) :
    Fin d → Matrix n n R := fun r ↦ twistedSeq q L C (a + r)

/-- Inverse of `twistedWindow q L a`. -/
def untwistedWindow {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ) (Y : Fin d → Matrix n n R) :
    Fin d → Matrix n n R :=
  if _ : 0 < d then fun j ↦ let r := (shiftFin d a).symm j
    twistMat (q ^ (-((a + r) / d))) (L ^ (-((a + r) / d))) (Y r)
  else Y

@[simp] theorem untwistedWindow_twistedWindow {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ)
    (C : Fin d → Matrix n n R) : untwistedWindow q L a (twistedWindow q L a C) = C := by
  funext j
  simp only [untwistedWindow, j.pos, ↓reduceDIte, twistedWindow, twistedSeq, twistMat_twistMat,
    ← zpow_add, neg_add_cancel, zpow_zero, twistMat_one_one]
  congr 1
  simpa only [shiftFin, j.pos, ↓reduceDIte, Equiv.coe_fn_mk] using
    (shiftFin d a).apply_symm_apply j

@[simp] theorem twistedWindow_untwistedWindow {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ)
    (Y : Fin d → Matrix n n R) : twistedWindow q L a (untwistedWindow q L a Y) = Y := by
  funext r
  have heq : (⟨((a + r) % d).toNat, emod_toNat_lt r.pos _⟩ : Fin d) = shiftFin d a r := by
    simp [shiftFin, r.pos]
  simp only [twistedWindow, twistedSeq, r.pos, ↓reduceDIte, untwistedWindow, heq,
    Equiv.symm_apply_apply, twistMat_twistMat, ← zpow_add, add_neg_cancel, zpow_zero,
    twistMat_one_one]

theorem twistedWindow_units_conj {d : ℕ} (G : (Matrix n n R)ˣ) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (a : ℤ) (C : Fin d → Matrix n n R) :
    (fun r ↦ (G : Matrix n n R) * twistedWindow q L a C r * (↑G⁻¹ : Matrix n n R)) =
      twistedWindow q (G * L * G⁻¹) a
        (fun i ↦ (G : Matrix n n R) * C i * (↑G⁻¹ : Matrix n n R)) := by
  funext r
  simp only [twistedWindow, twistedSeq, r.pos, ↓reduceDIte, twistMat_units_conj, conj_zpow]

theorem untwistedWindow_units_conj {d : ℕ} (G : (Matrix n n R)ˣ) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (a : ℤ) (Y : Fin d → Matrix n n R) :
    (fun i ↦ (G : Matrix n n R) * untwistedWindow q L a Y i * (↑G⁻¹ : Matrix n n R)) =
      untwistedWindow q (G * L * G⁻¹) a
        (fun r ↦ (G : Matrix n n R) * Y r * (↑G⁻¹ : Matrix n n R)) := by
  funext i; simp only [untwistedWindow, i.pos, ↓reduceDIte, twistMat_units_conj, conj_zpow]

private theorem units_zpow_blockTriangular {α : Type*} [LinearOrder α] {r : n → α}
    {L : (Matrix n n R)ˣ} (hL : (L : Matrix n n R).BlockTriangular r) (m : ℤ) :
    ((L ^ m : (Matrix n n R)ˣ) : Matrix n n R).BlockTriangular r := by
  have hLinv : (↑L⁻¹ : Matrix n n R).BlockTriangular r := by
    let _ := invertibleOfIsUnitDet (L : Matrix n n R) ((isUnit_iff_isUnit_det _).mp L.isUnit)
    simpa only [coe_units_inv] using blockTriangular_inv_of_blockTriangular hL
  cases m with
  | ofNat k => exact (by simpa [zpow_natCast, Units.val_pow_eq_pow_val] using hL.pow k)
  | negSucc k =>
    exact (by simpa [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val] using hLinv.pow (k + 1))

private theorem blockTriangular_twistMat_zpow {α : Type*} [LinearOrder α] {r : n → α}
    {q : Rˣ} {L : (Matrix n n R)ˣ} {X : Matrix n n R} (hL : (L : Matrix n n R).BlockTriangular r)
    (hX : X.BlockTriangular r) (m : ℤ) : (twistMat (q ^ m) (L ^ m) X).BlockTriangular r :=
  blockTriangular_twistMat (units_zpow_blockTriangular hL m)
    (by simpa only [zpow_neg] using units_zpow_blockTriangular hL (-m)) hX

/-- The shifted product `(∏_{j ≥ r} (z I - q⁻¹ C j)) * L * (∏_{j < r} (z I - C j))`. -/
noncomputable def shiftedProd {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (r : ℕ)
    (X : Fin d → Matrix n n R) : Matrix n n R[X] :=
  (((List.finRange d).drop r).map fun j ↦ (((q⁻¹ : Rˣ) : R) • X j).charmatrix).prod *
    (L : Matrix n n R).map Polynomial.C *
    (((List.finRange d).take r).map fun j ↦ (X j).charmatrix).prod

@[simp] theorem shiftedProd_self {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) :
    shiftedProd q L d X = (L : Matrix n n R).map Polynomial.C * charmatrixProd X := by
  simp [shiftedProd, charmatrixProd_def, List.ofFn_eq_map, List.drop_eq_nil_of_le,
    List.take_of_length_le]

@[simp] theorem shiftedProd_zero {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) :
    shiftedProd q L 0 X =
      charmatrixProd (fun j ↦ ((q⁻¹ : Rˣ) : R) • X j) * (L : Matrix n n R).map Polynomial.C := by
  simp [shiftedProd, charmatrixProd_def, List.ofFn_eq_map]

private theorem mul_prod_charmatrix_twistMat_inv {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (l : List (Fin d)) :
    (L : Matrix n n R).map Polynomial.C *
        (l.map fun j ↦ (twistMat q⁻¹ L⁻¹ (X j)).charmatrix).prod =
      (l.map fun j ↦ (((q⁻¹ : Rˣ) : R) • X j).charmatrix).prod *
        (L : Matrix n n R).map Polynomial.C := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hstep : (L : Matrix n n R).map Polynomial.C * (twistMat q⁻¹ L⁻¹ (X j)).charmatrix =
        (((q⁻¹ : Rˣ) : R) • X j).charmatrix * (L : Matrix n n R).map Polynomial.C := by
      have hconj : (twistMat q⁻¹ L⁻¹ (X j)).charmatrix =
          (↑L⁻¹ : Matrix n n R).map Polynomial.C * (((q⁻¹ : Rˣ) : R) • X j).charmatrix *
            (L : Matrix n n R).map Polynomial.C := by
        simpa [twistMat] using charmatrix_units_conj L⁻¹ (((q⁻¹ : Rˣ) : R) • X j)
      rw [hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ C_0 C_1, Matrix.one_mul]
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, hstep, Matrix.mul_assoc, ih,
      List.map_cons, List.prod_cons, Matrix.mul_assoc]

private theorem twistedWindow_of_le {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    {r : ℕ} (hr : r ≤ d) (C : Fin d → Matrix n n R) (k : Fin d) :
    twistedWindow q L ((r : ℤ) - d) C k =
      if hlt : (k : ℕ) < d - r then twistMat q⁻¹ L⁻¹ (C ⟨r + k, by have := k.isLt; omega⟩)
      else C ⟨(k : ℕ) - (d - r), by have := k.isLt; omega⟩ := by
  have hk := k.isLt; split_ifs with hlt
  · rw [twistedWindow, show (r : ℤ) - d + k = ((⟨r + k, by omega⟩ : Fin d) : ℤ) - d
      by simp; omega, twistedSeq_sub_nat k.pos, twistedSeq_fin]
  · rw [twistedWindow, show (r : ℤ) - d + k = ((⟨(k : ℕ) - (d - r), by omega⟩ : Fin d) : ℤ)
      by simp; omega, twistedSeq_fin]

theorem shiftedProd_eq_mul_charmatrixProd_twistedWindow {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    {r : ℕ} (hr : r ≤ d) (X : Fin d → Matrix n n R) :
    shiftedProd q L r X =
      (L : Matrix n n R).map Polynomial.C * charmatrixProd (twistedWindow q L (r - d) X) := by
  have hsplit : (List.ofFn fun k : Fin d ↦ (twistedWindow q L (r - d) X k).charmatrix) =
      (((List.finRange d).drop r).map fun j ↦ (twistMat q⁻¹ L⁻¹ (X j)).charmatrix) ++
      (((List.finRange d).take r).map fun j ↦ (X j).charmatrix) := by
    apply List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
    simp only [List.length_ofFn] at hk1
    rw [List.getElem_ofFn, twistedWindow_of_le q L hr]
    simp only [List.getElem_append, List.length_map, List.length_drop, List.length_finRange,
      List.getElem_map, List.getElem_drop, List.getElem_take, List.getElem_finRange]
    split_ifs <;> rfl
  rw [shiftedProd, charmatrixProd_def, hsplit, List.prod_append, ← Matrix.mul_assoc,
    mul_prod_charmatrix_twistMat_inv]

end TwistedSeq

section Presentation

/-- Entrywise linear tuple presentation `X ↦ fun i ↦ c i • (A i * X (π i) * B i)`. -/
noncomputable def linearMatrixTuplePresentation {R n : Type*} [CommRing R] [Fintype n] {d : ℕ}
    (c : Fin d → R) (A B : Fin d → Matrix n n R) (π : Fin d → Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R where
  denom := 1
  num p :=
    let M : Matrix n n (MvPolynomial (Fin d × n × n) R) :=
      (A p.1).map MvPolynomial.C * coordMatrix (Fin d) n n R (π p.1) * (B p.1).map MvPolynomial.C
    MvPolynomial.C (c p.1) * M p.2.1 p.2.2

@[simp] theorem dom_linearMatrixTuplePresentation {K n : Type*} [Field K] [Fintype n] {d : ℕ}
    (c : Fin d → K) (A B : Fin d → Matrix n n K) (π : Fin d → Fin d) :
    (linearMatrixTuplePresentation c A B π).dom = Set.univ := by
  ext x; simp [linearMatrixTuplePresentation, RationalMapPresentation.mem_dom_iff]

@[simp] theorem eval_linearMatrixTuplePresentation {K n : Type*} [Field K] [Fintype n] {d : ℕ}
    (c : Fin d → K) (A B : Fin d → Matrix n n K) (π : Fin d → Fin d) (X : Fin d → Matrix n n K) :
    (linearMatrixTuplePresentation c A B π).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (fun i ↦ c i • (A i * X (π i) * B i)) := by
  ext ⟨i, a, b⟩
  simp only [RationalMapPresentation.eval_apply, linearMatrixTuplePresentation, map_one, div_one,
    matrixTupleCoords_apply, map_mul, MvPolynomial.eval_C, Matrix.smul_apply, smul_eq_mul]
  have hm (M : Matrix n n K) : (M.map MvPolynomial.C).map
      (MvPolynomial.eval (matrixTupleCoords (Fin d) n n K X)) = M := by ext r s; simp
  have h := congrFun (congrFun (show
    ((A i).map MvPolynomial.C * coordMatrix (Fin d) n n K (π i) * (B i).map MvPolynomial.C).map
      (MvPolynomial.eval (matrixTupleCoords (Fin d) n n K X)) = A i * X (π i) * B i by
    rw [Matrix.map_mul, Matrix.map_mul, hm, hm, map_eval_coordMatrix]) a) b
  simpa using congrArg (c i * ·) h

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Polynomial presentation of `twistedWindow q L a`. -/
noncomputable def twistedWindowPresentation {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  linearMatrixTuplePresentation (fun r ↦ ((q ^ ((a + r) / d) : Rˣ) : R))
    (fun r ↦ ((L ^ ((a + r) / d) : (Matrix n n R)ˣ) : Matrix n n R))
    (fun r ↦ ((↑(L ^ ((a + r) / d))⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) (shiftFin d a)

/-- Polynomial presentation of `untwistedWindow q L a`. -/
noncomputable def untwistedWindowPresentation {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  linearMatrixTuplePresentation (fun j ↦ ((q ^ (-((a + (shiftFin d a).symm j) / d)) : Rˣ) : R))
    (fun j ↦ ((L ^ (-((a + (shiftFin d a).symm j) / d)) : (Matrix n n R)ˣ) : Matrix n n R))
    (fun j ↦ ((↑(L ^ (-((a + (shiftFin d a).symm j) / d)))⁻¹ : (Matrix n n R)ˣ) : Matrix n n R))
    (shiftFin d a).symm

@[simp] theorem dom_twistedWindowPresentation {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (a : ℤ) :
    (twistedWindowPresentation (d := d) q L a).dom = Set.univ :=
  dom_linearMatrixTuplePresentation _ _ _ _
@[simp] theorem dom_untwistedWindowPresentation {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (a : ℤ) :
    (untwistedWindowPresentation (d := d) q L a).dom = Set.univ :=
  dom_linearMatrixTuplePresentation _ _ _ _
@[simp] theorem eval_twistedWindowPresentation {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (a : ℤ) (C : Fin d → Matrix n n K) :
    (twistedWindowPresentation q L a).eval (matrixTupleCoords (Fin d) n n K C) =
      matrixTupleCoords (Fin d) n n K (twistedWindow q L a C) := by
  rw [twistedWindowPresentation, eval_linearMatrixTuplePresentation]
  congr 1; funext r; simp [twistedWindow, twistedSeq, shiftFin, r.pos, twistMat]
@[simp] theorem eval_untwistedWindowPresentation {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (a : ℤ) (Y : Fin d → Matrix n n K) :
    (untwistedWindowPresentation q L a).eval (matrixTupleCoords (Fin d) n n K Y) =
      matrixTupleCoords (Fin d) n n K (untwistedWindow q L a Y) := by
  rw [untwistedWindowPresentation, eval_linearMatrixTuplePresentation]
  congr 1; funext j; simp [untwistedWindow, j.pos, twistMat]

end Presentation

section SingleStep
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Domain condition for the forward Schlesinger step `Tᵢ`. -/
def CanSchlesingerStep {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (C : Fin d → Matrix n n K) : Prop :=
  CanWordFactorSwap (List.finRange (d - 1)) (twistedWindow q L ((i : ℤ) - d) C)
/-- The forward Schlesinger step `Tᵢ` at index `i : Fin d`. -/
noncomputable def schlesingerStep {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (C : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  untwistedWindow q L ((i : ℤ) + 1 - d)
    (wordFactorSwap (List.finRange (d - 1)) (twistedWindow q L ((i : ℤ) - d) C))
/-- Polynomial rational-map presentation of `schlesingerStep q L i`. -/
noncomputable def schlesingerStepPresentation {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) K :=
  (untwistedWindowPresentation q L ((i : ℤ) + 1 - d)).comp
    ((wordFactorSwapPresentation d n K (List.finRange (d - 1))).comp
      (twistedWindowPresentation q L ((i : ℤ) - d)))
/-- Domain condition for the inverse Schlesinger step `Tᵢ⁻¹`. -/
def CanSchlesingerStepInv {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (C : Fin d → Matrix n n K) : Prop :=
  CanWordFactorSwap (List.finRange (d - 1)).reverse (twistedWindow q L ((i : ℤ) + 1 - d) C)
/-- The inverse Schlesinger step `Tᵢ⁻¹` at index `i : Fin d`. -/
noncomputable def schlesingerStepInv {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (C : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  untwistedWindow q L ((i : ℤ) - d)
    (wordFactorSwap (List.finRange (d - 1)).reverse (twistedWindow q L ((i : ℤ) + 1 - d) C))
/-- Polynomial rational-map presentation of `schlesingerStepInv q L i`. -/
noncomputable def schlesingerStepInvPresentation {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) : RationalMapPresentation (Fin d × n × n) (Fin d × n × n) K :=
  (untwistedWindowPresentation q L ((i : ℤ) - d)).comp
    ((wordFactorSwapPresentation d n K (List.finRange (d - 1)).reverse).comp
      (twistedWindowPresentation q L ((i : ℤ) + 1 - d)))

@[simp] theorem mem_dom_schlesingerStepPresentation_iff {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) (C : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K C ∈ (schlesingerStepPresentation q L i).dom ↔
      CanSchlesingerStep q L i C := by simp [schlesingerStepPresentation, CanSchlesingerStep]
theorem eval_schlesingerStepPresentation {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {C : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i C) :
    (schlesingerStepPresentation q L i).eval (matrixTupleCoords (Fin d) n n K C) =
      matrixTupleCoords (Fin d) n n K (schlesingerStep q L i C) := by
  have h1 : CanWordFactorSwap (List.finRange (d - 1)) (twistedWindow q L ((i : ℤ) - d) C) := h
  rw [schlesingerStepPresentation, RationalMapPresentation.eval_comp _ _ (by simpa using h1),
    RationalMapPresentation.eval_comp _ _ (by simp), eval_twistedWindowPresentation,
    eval_wordFactorSwapPresentation _ h1, eval_untwistedWindowPresentation, schlesingerStep]
@[simp] theorem mem_dom_schlesingerStepInvPresentation_iff {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) (C : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K C ∈ (schlesingerStepInvPresentation q L i).dom ↔
      CanSchlesingerStepInv q L i C := by
  simp [schlesingerStepInvPresentation, CanSchlesingerStepInv]
theorem eval_schlesingerStepInvPresentation {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {C : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i C) :
    (schlesingerStepInvPresentation q L i).eval (matrixTupleCoords (Fin d) n n K C) =
      matrixTupleCoords (Fin d) n n K (schlesingerStepInv q L i C) := by
  have h1 : CanWordFactorSwap (List.finRange (d - 1)).reverse
      (twistedWindow q L ((i : ℤ) + 1 - d) C) := h
  rw [schlesingerStepInvPresentation, RationalMapPresentation.eval_comp _ _ (by simpa using h1),
    RationalMapPresentation.eval_comp _ _ (by simp), eval_twistedWindowPresentation,
    eval_wordFactorSwapPresentation _ h1, eval_untwistedWindowPresentation, schlesingerStepInv]

theorem canSchlesingerStepInv_schlesingerStep {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i C) :
    CanSchlesingerStepInv q L i (schlesingerStep q L i C) := by
  rw [CanSchlesingerStepInv, schlesingerStep, twistedWindow_untwistedWindow]
  exact canWordFactorSwap_reverse h
@[simp] theorem schlesingerStepInv_schlesingerStep {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ}
    {i : Fin d} {C : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i C) :
    schlesingerStepInv q L i (schlesingerStep q L i C) = C := by
  rw [schlesingerStepInv, schlesingerStep, twistedWindow_untwistedWindow,
    wordFactorSwap_reverse_wordFactorSwap h, untwistedWindow_twistedWindow]
theorem canSchlesingerStep_schlesingerStepInv {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i C) :
    CanSchlesingerStep q L i (schlesingerStepInv q L i C) := by
  rw [CanSchlesingerStep, schlesingerStepInv, twistedWindow_untwistedWindow]
  simpa only [List.reverse_reverse] using canWordFactorSwap_reverse h
@[simp] theorem schlesingerStep_schlesingerStepInv {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ}
    {i : Fin d} {C : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i C) :
    schlesingerStep q L i (schlesingerStepInv q L i C) = C := by
  rw [schlesingerStep, schlesingerStepInv, twistedWindow_untwistedWindow]
  have hr := wordFactorSwap_reverse_wordFactorSwap h
  rw [List.reverse_reverse] at hr; rw [hr, untwistedWindow_twistedWindow]

/-- The forward step equation: `shiftedProd (i + 1) (Tᵢ C) = shiftedProd i C`. -/
theorem shiftedProd_schlesingerStep {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i C) :
    shiftedProd q L ((i : ℕ) + 1) (schlesingerStep q L i C) = shiftedProd q L i C := by
  rw [shiftedProd_eq_mul_charmatrixProd_twistedWindow q L i.isLt,
    shiftedProd_eq_mul_charmatrixProd_twistedWindow q L i.isLt.le, schlesingerStep,
    show (((i : ℕ) + 1 : ℕ) : ℤ) - d = (i : ℤ) + 1 - d by push_cast; rfl,
    twistedWindow_untwistedWindow, charmatrixProd_wordFactorSwap h]

/-- The inverse step equation: `shiftedProd i (Tᵢ⁻¹ C) = shiftedProd (i + 1) C`. -/
theorem shiftedProd_schlesingerStepInv {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i C) :
    shiftedProd q L i (schlesingerStepInv q L i C) = shiftedProd q L ((i : ℕ) + 1) C := by
  rw [shiftedProd_eq_mul_charmatrixProd_twistedWindow q L i.isLt.le,
    shiftedProd_eq_mul_charmatrixProd_twistedWindow q L i.isLt, schlesingerStepInv,
    show (((i : ℕ) + 1 : ℕ) : ℤ) - d = (i : ℤ) + 1 - d by push_cast; rfl,
    twistedWindow_untwistedWindow, charmatrixProd_wordFactorSwap h]

private theorem finRotate_eq_mk {d a b : ℕ} (ha : a < d) (hb : b < d)
    (h : if a + 1 < d then a + 1 = b else 0 = b) : finRotate d ⟨a, ha⟩ = ⟨b, hb⟩ := by
  cases d with
  | zero => omega
  | succ d =>
    apply Fin.ext; rw [coe_finRotate]; dsimp only
    by_cases h1 : a < d
    · simp_all [Fin.last, ne_of_lt]
    · have : a = d := by omega
      subst this; simp_all [Fin.last]

private theorem finRotate_inv_eq_mk {d a b : ℕ} (ha : a < d) (hb : b < d)
    (h : if b + 1 < d then b + 1 = a else 0 = a) : (finRotate d)⁻¹ ⟨a, ha⟩ = ⟨b, hb⟩ :=
  (finRotate d).symm_apply_eq.mpr (finRotate_eq_mk hb ha h).symm

private theorem charpoly_twistedWindow_of_le {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ)
    {r : ℕ} (hr : r ≤ d) (C : Fin d → Matrix n n K) (k : Fin d) :
    (twistedWindow q L ((r : ℤ) - d) C k).charpoly =
      if hlt : (k : ℕ) < d - r then
        (C ⟨r + k, by have := k.isLt; omega⟩).charpoly.scaleRoots ((q⁻¹ : Kˣ) : K)
      else (C ⟨(k : ℕ) - (d - r), by have := k.isLt; omega⟩).charpoly := by
  rw [twistedWindow_of_le q L hr]; split_ifs <;> simp [charpoly_twistMat]

private theorem charpoly_untwistedWindow_of_le {d : ℕ} (q : Kˣ) (L : (Matrix n n K)ˣ)
    {r : ℕ} (hr : r ≤ d) (Y : Fin d → Matrix n n K) (j : Fin d) :
    (untwistedWindow q L ((r : ℤ) - d) Y j).charpoly =
      if hle : r ≤ (j : ℕ) then (Y ⟨(j : ℕ) - r, by have := j.isLt; omega⟩).charpoly.scaleRoots q
      else (Y ⟨d - r + j, by omega⟩).charpoly := by
  have hd := j.pos; have hd' : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; have hj := j.isLt
  rw [untwistedWindow, dite_eq_left hd, charpoly_twistMat]; split_ifs with hle
  · let k : Fin d := ⟨(j : ℕ) - r, by omega⟩
    have hsum : (r : ℤ) - d + (k : ℤ) = (j : ℤ) - d := by simp only [k]; omega
    have hs : (shiftFin d ((r : ℤ) - d)).symm j = k := (shiftFin d _).symm_apply_eq.mpr <|
      Fin.ext <| by
        have h1 := shiftFin_val_eq_emod hd ((r : ℤ) - d) k
        rw [hsum, Int.sub_emod_right, Int.emod_eq_of_lt (Nat.cast_nonneg _)
          (Nat.cast_lt.mpr hj)] at h1; omega
    have hdiv : ((r : ℤ) - d + (k : ℤ)) / d = -1 := by
      rw [show (r : ℤ) - d + (k : ℤ) = (j : ℤ) + (-1) * d by omega, Int.add_mul_ediv_right _ _ hd',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hj), zero_add]
    rw [hs, hdiv, neg_neg, zpow_one]
  · let k : Fin d := ⟨d - r + j, by omega⟩
    have hsum : (r : ℤ) - d + (k : ℤ) = (j : ℤ) := by simp only [k]; omega
    have hs : (shiftFin d ((r : ℤ) - d)).symm j = k := (shiftFin d _).symm_apply_eq.mpr <|
      Fin.ext <| by
        have h1 := shiftFin_val_eq_emod hd ((r : ℤ) - d) k
        rw [hsum, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hj)] at h1; omega
    rw [hs, hsum, Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hj),
      neg_zero, zpow_zero, Units.val_one, scaleRoots_one]

/-- Forward step scales factor `i`'s characteristic polynomial by `q⁻¹` and leaves others. -/
theorem charpoly_schlesingerStep {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i C) (j : Fin d) :
    (schlesingerStep q L i C j).charpoly =
      if j = i then (C i).charpoly.scaleRoots ((q⁻¹ : Kˣ) : K) else (C j).charpoly := by
  have hcast : (i : ℤ) + 1 - d = (((i : ℕ) + 1 : ℕ) : ℤ) - d := by push_cast; rfl
  rw [schlesingerStep, hcast, charpoly_untwistedWindow_of_le q L i.isLt]
  by_cases hle : (i : ℕ) + 1 ≤ (j : ℕ) <;> by_cases hji : j = i
  · omega
  · simp only [hle, hji, ↓reduceDIte, ↓reduceIte, charpoly_wordFactorSwap h,
      permCoxeterSystem_wordProd_finRange]
    rw [finRotate_eq_mk (by omega) (show (j : ℕ) - i < d by omega) (by split_ifs <;> omega),
      charpoly_twistedWindow_of_le q L i.isLt.le, dite_eq_left (by dsimp; omega),
      ← scaleRoots_mul, Units.inv_mul, scaleRoots_one]; congr 2; apply Fin.ext; dsimp; omega
  · subst hji; simp only [hle, ↓reduceDIte, ↓reduceIte, charpoly_wordFactorSwap h,
      permCoxeterSystem_wordProd_finRange]
    rw [finRotate_eq_mk (by omega) j.pos (by split_ifs <;> omega),
      charpoly_twistedWindow_of_le q L j.isLt.le, dite_eq_left (by dsimp; omega)]; congr 2
  · simp only [hle, hji, ↓reduceDIte, ↓reduceIte, charpoly_wordFactorSwap h,
      permCoxeterSystem_wordProd_finRange]
    rw [finRotate_eq_mk (by omega) (show d - i + j < d by omega) (by split_ifs <;> omega),
      charpoly_twistedWindow_of_le q L i.isLt.le, dite_eq_right (by dsimp; omega)]
    congr 1; apply congrArg C; apply Fin.ext; dsimp; omega

/-- Inverse step scales factor `i`'s characteristic polynomial by `q` and leaves others. -/
theorem charpoly_schlesingerStepInv {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i C) (j : Fin d) :
    (schlesingerStepInv q L i C j).charpoly =
      if j = i then (C i).charpoly.scaleRoots (q : K) else (C j).charpoly := by
  have hcast : (i : ℤ) + 1 - d = (((i : ℕ) + 1 : ℕ) : ℤ) - d := by push_cast; rfl
  rw [schlesingerStepInv, charpoly_untwistedWindow_of_le q L i.isLt.le]
  by_cases hle : (i : ℕ) ≤ (j : ℕ) <;> by_cases hji : j = i
  · subst hji; simp only [hle, ↓reduceDIte, ↓reduceIte, charpoly_wordFactorSwap h,
      permCoxeterSystem_wordProd_reverse_finRange]
    rw [finRotate_inv_eq_mk (by omega) (show d - 1 < d by omega) (by split_ifs <;> omega),
      hcast, charpoly_twistedWindow_of_le q L j.isLt, dite_eq_right (by dsimp; omega)]
    congr 2; apply congrArg C; apply Fin.ext; dsimp; omega
  · simp only [hle, hji, ↓reduceDIte, ↓reduceIte, charpoly_wordFactorSwap h,
      permCoxeterSystem_wordProd_reverse_finRange]
    rw [finRotate_inv_eq_mk (by omega) (show (j : ℕ) - ((i : ℕ) + 1) < d by omega)
        (by split_ifs <;> omega), hcast, charpoly_twistedWindow_of_le q L i.isLt,
      dite_eq_left (by dsimp; omega), ← scaleRoots_mul, Units.inv_mul, scaleRoots_one]
    congr 2; apply Fin.ext; dsimp; omega
  · omega
  · simp only [hle, hji, ↓reduceDIte, ↓reduceIte, charpoly_wordFactorSwap h,
      permCoxeterSystem_wordProd_reverse_finRange]
    rw [finRotate_inv_eq_mk (by omega) (show d - ((i : ℕ) + 1) + j < d by omega)
        (by split_ifs <;> omega), hcast, charpoly_twistedWindow_of_le q L i.isLt,
      dite_eq_right (by dsimp; omega)]; congr 2; apply Fin.ext; dsimp; omega

private theorem pairwise_isCoprime_charpoly_twistedWindow {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ}
    {r : ℕ} (hr : r ≤ d) {X : Fin d → Matrix n n K}
    (hcop : _root_.Pairwise fun a b ↦ IsCoprime (X a).charpoly (X b).charpoly)
    (hcross : ∀ a b : Fin d, r ≤ (a : ℕ) → (b : ℕ) < r →
      IsCoprime ((X a).charpoly.scaleRoots ((q⁻¹ : Kˣ) : K)) (X b).charpoly) :
    _root_.Pairwise fun k₁ k₂ ↦
      IsCoprime (twistedWindow q L ((r : ℤ) - d) X k₁).charpoly
        (twistedWindow q L ((r : ℤ) - d) X k₂).charpoly := by
  intro k₁ k₂ hne; rw [charpoly_twistedWindow_of_le q L hr, charpoly_twistedWindow_of_le q L hr]
  split_ifs with h1 h2
  · exact isCoprime_scaleRoots _ _ ((q⁻¹ : Kˣ) : K) q⁻¹.isUnit
      (hcop fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  · exact hcross _ _ (Nat.le_add_right _ _) (show (k₂ : ℕ) - (d - r) < r by have := k₂.isLt; omega)
  · exact (hcross _ _ (Nat.le_add_right _ _)
      (show (k₁ : ℕ) - (d - r) < r by have := k₁.isLt; omega)).symm
  · exact hcop fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))

private theorem eq_of_twistedWindow_eq_charpoly {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ}
    {r : ℕ} (hr : r ≤ d) {X Y : Fin d → Matrix n n K}
    (heq : shiftedProd q L r X = shiftedProd q L r Y)
    (hchar : ∀ j, (X j).charpoly = (Y j).charpoly)
    (hcop : _root_.Pairwise fun a b ↦ IsCoprime (X a).charpoly (X b).charpoly)
    (hcross : ∀ a b : Fin d, r ≤ (a : ℕ) → (b : ℕ) < r →
      IsCoprime ((X a).charpoly.scaleRoots ((q⁻¹ : Kˣ) : K)) (X b).charpoly) : X = Y := by
  rw [shiftedProd_eq_mul_charmatrixProd_twistedWindow q L hr,
    shiftedProd_eq_mul_charmatrixProd_twistedWindow q L hr] at heq
  have hprod : charmatrixProd (twistedWindow q L ((r : ℤ) - d) X) =
      charmatrixProd (twistedWindow q L ((r : ℤ) - d) Y) := by
    have := congrArg (fun M ↦ (↑L⁻¹ : Matrix n n K).map Polynomial.C * M) heq
    simpa only [← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ C_0 C_1, Matrix.one_mul] using this
  have hW : twistedWindow q L ((r : ℤ) - d) X = twistedWindow q L ((r : ℤ) - d) Y :=
    eq_of_charmatrixProd_eq hprod (fun k ↦ by
      rw [charpoly_twistedWindow_of_le q L hr, charpoly_twistedWindow_of_le q L hr]
      split_ifs <;> simp [hchar])
      (pairwise_isCoprime_charpoly_twistedWindow hr hcop hcross)
  simpa only [untwistedWindow_twistedWindow] using congrArg (untwistedWindow q L ((r : ℤ) - d)) hW

/-- Uniqueness of the forward step `Tᵢ` from its step equation and characteristic polynomials. -/
theorem eq_schlesingerStep_of_shiftedProd_eq {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C C' : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i C)
    (heq : shiftedProd q L ((i : ℕ) + 1) C' = shiftedProd q L i C)
    (hchar : ∀ j, (C' j).charpoly =
      if j = i then (C i).charpoly.scaleRoots ((q⁻¹ : Kˣ) : K) else (C j).charpoly)
    (hcop : _root_.Pairwise fun a b ↦ IsCoprime (C' a).charpoly (C' b).charpoly)
    (hcross : ∀ a b : Fin d, (i : ℕ) + 1 ≤ (a : ℕ) → (b : ℕ) < (i : ℕ) + 1 →
      IsCoprime ((C' a).charpoly.scaleRoots ((q⁻¹ : Kˣ) : K)) (C' b).charpoly) :
    C' = schlesingerStep q L i C :=
  eq_of_twistedWindow_eq_charpoly i.isLt (heq.trans (shiftedProd_schlesingerStep h).symm)
    (fun j ↦ (hchar j).trans (charpoly_schlesingerStep h j).symm) hcop hcross

/-- Uniqueness of the inverse step `Tᵢ⁻¹` from its step equation and characteristic polynomials. -/
theorem eq_schlesingerStepInv_of_shiftedProd_eq {d : ℕ} {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C C' : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i C)
    (heq : shiftedProd q L i C' = shiftedProd q L ((i : ℕ) + 1) C)
    (hchar : ∀ j, (C' j).charpoly =
      if j = i then (C i).charpoly.scaleRoots (q : K) else (C j).charpoly)
    (hcop : _root_.Pairwise fun a b ↦ IsCoprime (C' a).charpoly (C' b).charpoly)
    (hcross : ∀ a b : Fin d, (i : ℕ) ≤ (a : ℕ) → (b : ℕ) < (i : ℕ) →
      IsCoprime ((C' a).charpoly.scaleRoots ((q⁻¹ : Kˣ) : K)) (C' b).charpoly) :
    C' = schlesingerStepInv q L i C :=
  eq_of_twistedWindow_eq_charpoly i.isLt.le (heq.trans (shiftedProd_schlesingerStepInv h).symm)
    (fun j ↦ (hchar j).trans (charpoly_schlesingerStepInv h j).symm) hcop hcross

theorem canSchlesingerStep_units_conj_iff {d : ℕ} (G : (Matrix n n K)ˣ) (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) (C : Fin d → Matrix n n K) :
    CanSchlesingerStep q (G * L * G⁻¹) i (fun j ↦ (G : Matrix n n K) * C j * (↑G⁻¹ : Matrix n n K))
      ↔ CanSchlesingerStep q L i C := by
  rw [CanSchlesingerStep, CanSchlesingerStep, ← twistedWindow_units_conj,
    canWordFactorSwap_units_conj_iff]
theorem schlesingerStep_units_conj {d : ℕ} (G : (Matrix n n K)ˣ) (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) (C : Fin d → Matrix n n K) :
    schlesingerStep q (G * L * G⁻¹) i (fun j ↦ (G : Matrix n n K) * C j * (↑G⁻¹ : Matrix n n K)) =
      fun j ↦ (G : Matrix n n K) * schlesingerStep q L i C j * (↑G⁻¹ : Matrix n n K) := by
  rw [schlesingerStep, schlesingerStep, ← twistedWindow_units_conj, wordFactorSwap_units_conj,
    ← untwistedWindow_units_conj]
theorem canSchlesingerStepInv_units_conj_iff {d : ℕ} (G : (Matrix n n K)ˣ) (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) (C : Fin d → Matrix n n K) :
    CanSchlesingerStepInv q (G * L * G⁻¹) i
      (fun j ↦ (G : Matrix n n K) * C j * (↑G⁻¹ : Matrix n n K)) ↔
      CanSchlesingerStepInv q L i C := by
  rw [CanSchlesingerStepInv, CanSchlesingerStepInv, ← twistedWindow_units_conj,
    canWordFactorSwap_units_conj_iff]
theorem schlesingerStepInv_units_conj {d : ℕ} (G : (Matrix n n K)ˣ) (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) (C : Fin d → Matrix n n K) :
    schlesingerStepInv q (G * L * G⁻¹) i
      (fun j ↦ (G : Matrix n n K) * C j * (↑G⁻¹ : Matrix n n K)) =
      fun j ↦ (G : Matrix n n K) * schlesingerStepInv q L i C j * (↑G⁻¹ : Matrix n n K) := by
  rw [schlesingerStepInv, schlesingerStepInv, ← twistedWindow_units_conj,
    wordFactorSwap_units_conj, ← untwistedWindow_units_conj]

private theorem blockTriangular_twistedWindow {d : ℕ} {α : Type*} [LinearOrder α] {r : n → α}
    {q : Kˣ} {L : (Matrix n n K)ˣ} {a : ℤ} {C : Fin d → Matrix n n K}
    (hL : (L : Matrix n n K).BlockTriangular r) (hC : ∀ j, (C j).BlockTriangular r) (k : Fin d) :
    (twistedWindow q L a C k).BlockTriangular r := by
  simp only [twistedWindow, twistedSeq, k.pos, ↓reduceDIte]
  exact blockTriangular_twistMat_zpow hL (hC _) _

private theorem pairwise_diag_disjoint_twistedWindow {d : ℕ} {α : Type*} [LinearOrder α]
    {r : n → α} (hr : Function.Injective r) {q : Kˣ} {L : (Matrix n n K)ˣ} {t : ℕ} (ht : t ≤ d)
    {C : Fin d → Matrix n n K} (hL : (L : Matrix n n K).BlockTriangular r)
    (hC : ∀ j, (C j).BlockTriangular r)
    (hdisj : _root_.Pairwise fun a b ↦ ∀ i₁ i₂, C a i₁ i₁ ≠ C b i₂ i₂)
    (hcross : ∀ a b : Fin d, t ≤ (a : ℕ) → (b : ℕ) < t →
      ∀ i₁ i₂, ((q⁻¹ : Kˣ) : K) * C a i₁ i₁ ≠ C b i₂ i₂) :
    _root_.Pairwise fun k₁ k₂ ↦ ∀ i₁ i₂,
      twistedWindow q L ((t : ℤ) - d) C k₁ i₁ i₁ ≠
        twistedWindow q L ((t : ℤ) - d) C k₂ i₂ i₂ := by
  have hdiag (k : Fin d) (a : n) : twistedWindow q L ((t : ℤ) - d) C k a a =
      if hlt : (k : ℕ) < d - t then ((q⁻¹ : Kˣ) : K) * C ⟨t + k, by have := k.isLt; omega⟩ a a
      else C ⟨(k : ℕ) - (d - t), by have := k.isLt; omega⟩ a a := by
    rw [twistedWindow_of_le q L ht]; split_ifs with hlt
    · have hLinv : (↑L⁻¹ : Matrix n n K).BlockTriangular r := by
        let _ := invertibleOfIsUnitDet (L : Matrix n n K) ((isUnit_iff_isUnit_det _).mp L.isUnit)
        simpa only [coe_units_inv] using blockTriangular_inv_of_blockTriangular hL
      exact twistMat_diag_of_blockTriangular hr hLinv (by simpa using hL) (hC _) a
    · rfl
  intro k₁ k₂ hne i₁ i₂; rw [hdiag k₁ i₁, hdiag k₂ i₂]
  split_ifs with h1' h2'
  · have hne' : (⟨t + k₁, by omega⟩ : Fin d) ≠ ⟨t + k₂, by omega⟩ :=
      fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact fun he ↦ hdisj hne' i₁ i₂ (mul_left_cancel₀ q⁻¹.ne_zero he)
  · exact hcross _ _ (Nat.le_add_right _ _)
      (show (k₂ : ℕ) - (d - t) < t by have := k₂.isLt; omega) i₁ i₂
  · exact (hcross _ _ (Nat.le_add_right _ _)
      (show (k₁ : ℕ) - (d - t) < t by have := k₁.isLt; omega) i₂ i₁).symm
  · exact hdisj (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) i₁ i₂

/-- Under `BlockTriangular r` and diagonal separation, `CanSchlesingerStep` holds. -/
theorem canSchlesingerStep_of_blockTriangular {d : ℕ} {α : Type*} [LinearOrder α] {r : n → α}
    (hr : Function.Injective r) {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (hL : (L : Matrix n n K).BlockTriangular r)
    (hC : ∀ j, (C j).BlockTriangular r)
    (hdisj : _root_.Pairwise fun a b ↦ ∀ i₁ i₂, C a i₁ i₁ ≠ C b i₂ i₂)
    (hcross : ∀ a b : Fin d, (i : ℕ) ≤ a → (b : ℕ) < i →
      ∀ i₁ i₂, ((q⁻¹ : Kˣ) : K) * C a i₁ i₁ ≠ C b i₂ i₂) : CanSchlesingerStep q L i C :=
  List.canWordFactorSwap_of_blockTriangular hr _ (blockTriangular_twistedWindow hL hC)
    (pairwise_diag_disjoint_twistedWindow hr i.isLt.le hL hC hdisj hcross)

/-- `schlesingerStep` preserves `BlockTriangular r`. -/
theorem blockTriangular_schlesingerStep {d : ℕ} {α : Type*} [LinearOrder α] {r : n → α}
    (hr : Function.Injective r) {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (hL : (L : Matrix n n K).BlockTriangular r)
    (hC : ∀ j, (C j).BlockTriangular r)
    (hdisj : _root_.Pairwise fun a b ↦ ∀ i₁ i₂, C a i₁ i₁ ≠ C b i₂ i₂)
    (hcross : ∀ a b : Fin d, (i : ℕ) ≤ a → (b : ℕ) < i →
      ∀ i₁ i₂, ((q⁻¹ : Kˣ) : K) * C a i₁ i₁ ≠ C b i₂ i₂) (j : Fin d) :
    (schlesingerStep q L i C j).BlockTriangular r := by
  have hY := List.blockTriangular_wordFactorSwap hr (List.finRange (d - 1))
    (blockTriangular_twistedWindow hL hC)
    (pairwise_diag_disjoint_twistedWindow hr i.isLt.le hL hC hdisj hcross)
  simp only [schlesingerStep, untwistedWindow, j.pos, ↓reduceDIte]
  exact blockTriangular_twistMat_zpow hL (hY _) _

/-- `CanSchlesingerStepInv` holds under `BlockTriangular r` and diagonal separation. -/
theorem canSchlesingerStepInv_of_blockTriangular {d : ℕ} {α : Type*} [LinearOrder α] {r : n → α}
    (hr : Function.Injective r) {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (hL : (L : Matrix n n K).BlockTriangular r)
    (hC : ∀ j, (C j).BlockTriangular r)
    (hdisj : _root_.Pairwise fun a b ↦ ∀ i₁ i₂, C a i₁ i₁ ≠ C b i₂ i₂)
    (hcross : ∀ a b : Fin d, (i : ℕ) + 1 ≤ a → (b : ℕ) < (i : ℕ) + 1 →
      ∀ i₁ i₂, ((q⁻¹ : Kˣ) : K) * C a i₁ i₁ ≠ C b i₂ i₂) : CanSchlesingerStepInv q L i C := by
  rw [CanSchlesingerStepInv, show (i : ℤ) + 1 - d = (((i : ℕ) + 1 : ℕ) : ℤ) - d by push_cast; rfl]
  exact List.canWordFactorSwap_of_blockTriangular hr _ (blockTriangular_twistedWindow hL hC)
    (pairwise_diag_disjoint_twistedWindow hr i.isLt hL hC hdisj hcross)

/-- `schlesingerStepInv` preserves `BlockTriangular r`. -/
theorem blockTriangular_schlesingerStepInv {d : ℕ} {α : Type*} [LinearOrder α] {r : n → α}
    (hr : Function.Injective r) {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (hL : (L : Matrix n n K).BlockTriangular r)
    (hC : ∀ j, (C j).BlockTriangular r)
    (hdisj : _root_.Pairwise fun a b ↦ ∀ i₁ i₂, C a i₁ i₁ ≠ C b i₂ i₂)
    (hcross : ∀ a b : Fin d, (i : ℕ) + 1 ≤ a → (b : ℕ) < (i : ℕ) + 1 →
      ∀ i₁ i₂, ((q⁻¹ : Kˣ) : K) * C a i₁ i₁ ≠ C b i₂ i₂) (j : Fin d) :
    (schlesingerStepInv q L i C j).BlockTriangular r := by
  have hY := List.blockTriangular_wordFactorSwap hr (List.finRange (d - 1)).reverse
    (blockTriangular_twistedWindow hL hC)
    (pairwise_diag_disjoint_twistedWindow hr i.isLt hL hC hdisj hcross)
  simp only [schlesingerStepInv, untwistedWindow, j.pos, ↓reduceDIte,
    show (i : ℤ) + 1 - d = (((i : ℕ) + 1 : ℕ) : ℤ) - d by push_cast; rfl]
  exact blockTriangular_twistMat_zpow hL (hY _) _

end SingleStep

end TauCeti
