/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly

/-!
# Branching vector and branching kernel for `GL_{N+1} ↓ GL_N × GL_1`

For Young diagrams `γ` (with at most `N + 1` rows) and `κ` (with at most `N` rows), the
**branching vector** `TauCeti.DualWeylModule.branchVector` is the product of two highest-weight
bideterminants in the `(N + 1) × n` matrix of variables:

* for `γ`, the highest-weight bideterminant rotated cyclically so that the last row `Fin.last N`
  stands first (and therefore appears in every column of `γ` of positive height);
* for `κ`, the highest-weight bideterminant in the standard row order (so that `Fin.last N` does
  not appear in any column of `κ`).

Evaluating `mvPolynomialMulLeft (Matrix.blockSucc xᵀ) (branchVector ...)` at a matrix `y` yields
the **branching kernel** `TauCeti.DualWeylModule.branchKernel`.

## Main definitions

* `TauCeti.DualWeylModule.branchVector`: the branching vector polynomial for `(γ, κ)`.
* `TauCeti.DualWeylModule.branchKernel`: the branching kernel at `x : Matrix (Fin N) (Fin N) R`
  and `y : Matrix (Fin (N + 1)) (Fin n) R`.

## Main results

* `TauCeti.DualWeylModule.branchVector_def` and `TauCeti.DualWeylModule.branchKernel_def`:
  definitional unfoldings.
* `TauCeti.DualWeylModule.branchVector_ne_zero`: `branchVector R` is nonzero over every nontrivial
  commutative ring `R`.
* `TauCeti.DualWeylModule.branchVector_eq_gramPoly_mul_gramPoly`: factorization of `branchVector`
  into the product of two evaluation `gramPoly` polynomials.
* `TauCeti.DualWeylModule.map_branchVector` and `TauCeti.DualWeylModule.map_branchKernel`:
  commutation with base change along any ring homomorphism `φ : R →+* S`.
* `TauCeti.DualWeylModule.branchVector_mem_dualWeylModule`: `branchVector` lies in the dual Weyl
  module of column degrees `γ.rowLen c + κ.rowLen c`.
* `TauCeti.DualWeylModule.mvPolynomialMulLeft_diagonal_branchVector`: diagonal torus weight of
  `branchVector`.
* `TauCeti.DualWeylModule.mvPolynomialMulLeft_diagonal_snoc_branchVector`: scaling the last row
  by `s` multiplies `branchVector` by `s ^ γ.rowLen 0`.
* `TauCeti.DualWeylModule.branchKernel_mul_blockSucc`: equivariance of `branchKernel` under
  `diag(1, …, 1, s) * blockSucc g`.

## Provenance

Adapted from `New.GL.branchVector`, `New.GL.rowSubst_branchVector`, `New.GL.branchKernel`,
`New.GL.map_branchKernel`, and `New.GL.branchKernel_blockScalar` in
`src/Lib/GLn/Branching/NormBound.lean` and `src/Lib/GLn/Branching/IntegralMap.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`, specialized here to a single `GL_{N+1}` in the standard bideterminant model
over any commutative ring `R`.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {γ κ : YoungDiagram}

variable (R) in
/-- The **branching vector** for `(γ, κ)` in `MvPolynomial (Fin (N + 1) × Fin n) R`: the product
of the highest-weight bideterminant of `γ` with rows rotated cyclically so `Fin.last N` is first,
and the highest-weight bideterminant of `κ` in the standard row order. -/
noncomputable def branchVector (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) :
    MvPolynomial (Fin (N + 1) × Fin n) R :=
  mvPolynomialMulLeft ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R).submatrix
      (finRotate (N + 1)).symm id)
    (bideterminant R γ hγn (ssytFilling (BoundedSSYT.highestWeight γ hγ))) *
  bideterminant R κ hκn (ssytFilling (BoundedSSYT.highestWeight κ (hκ.trans (Nat.le_succ N))))

/-- Definitional unfolding of `branchVector`. -/
theorem branchVector_def (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) :
    branchVector R hγ hκ hγn hκn =
      mvPolynomialMulLeft ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R).submatrix
          (finRotate (N + 1)).symm id)
        (bideterminant R γ hγn (ssytFilling (BoundedSSYT.highestWeight γ hγ))) *
      bideterminant R κ hκn
        (ssytFilling (BoundedSSYT.highestWeight κ (hκ.trans (Nat.le_succ N)))) :=
  (rfl)

/-- If every leading `μ.colLen j × μ.colLen j` submatrix of `M` is upper- or lower-triangular with
`1`s on the diagonal, then the highest-weight bideterminant of `μ` evaluates to `1` at `M`. -/
private theorem eval_bideterminant_highestWeight_eq_one {M : Matrix (Fin (N + 1)) (Fin n) R}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N + 1) (hμn : μ.colLen 0 ≤ n)
    (hdiag : ∀ {j : ℕ} (a : Fin (μ.colLen j)),
      M (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) a)
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμn) a) = 1)
    (htri : (∀ {j : ℕ} (a b : Fin (μ.colLen j)), b < a →
        M (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) a)
          (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμn) b) = 0) ∨
      (∀ {j : ℕ} (a b : Fin (μ.colLen j)), a < b →
        M (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) a)
          (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμn) b) = 0)) :
    eval (fun p ↦ M p.1 p.2)
      (bideterminant R μ hμn (ssytFilling (BoundedSSYT.highestWeight μ hμ))) = 1 := by
  rw [bideterminant_eq_prod_range R μ hμn _ (hK := le_rfl), map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [eval_columnMinor_highestWeight]
  rcases htri with hup | hlo
  · rw [Matrix.det_of_isUpperTriangular fun a b hab ↦ by
      rw [Matrix.submatrix_apply]; exact hup a b hab]
    exact Finset.prod_eq_one fun a _ ↦ by rw [Matrix.submatrix_apply]; exact hdiag a
  · rw [Matrix.det_of_isLowerTriangular _ fun a b hab ↦ by
      rw [Matrix.submatrix_apply]; exact hlo a b hab]
    exact Finset.prod_eq_one fun a _ ↦ by rw [Matrix.submatrix_apply]; exact hdiag a

/-- The branching vector `branchVector R` is nonzero over every nontrivial commutative ring `R`. -/
theorem branchVector_ne_zero [Nontrivial R] (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) :
    branchVector R hγ hκ hγn hκn ≠ 0 := by
  -- Evaluate at the band matrix `y` with `1`s on the main diagonal and first superdiagonal in the
  -- first `N` rows, and `1` only in column `0` of the last row. Its leading minors for `κ` are
  -- upper unitriangular, while rotating the last row to the top makes the leading minors for `γ`
  -- lower unitriangular; hence both factors evaluate to `1`.
  let y : Matrix (Fin (N + 1)) (Fin n) R := fun i j ↦
    if i = Fin.last N then (if (j : ℕ) = 0 then 1 else 0)
    else (if (i : ℕ) = j ∨ (i : ℕ) + 1 = j then 1 else 0)
  have hκ_entry : ∀ {j : ℕ} (a b : Fin (κ.colLen j)),
      y (Fin.castLE ((κ.colLen_anti 0 j (Nat.zero_le j)).trans (hκ.trans (Nat.le_succ N))) a)
        (Fin.castLE ((κ.colLen_anti 0 j (Nat.zero_le j)).trans hκn) b) =
        if (a : ℕ) = b ∨ (a : ℕ) + 1 = b then 1 else 0 := fun {j} a b ↦ by
    have haN : (a : ℕ) < N := a.isLt.trans_le ((κ.colLen_anti 0 j (Nat.zero_le j)).trans hκ)
    simp [y, Fin.ext_iff, haN.ne]
  have hκ_eval : eval (fun p ↦ y p.1 p.2) (bideterminant R κ hκn
      (ssytFilling (BoundedSSYT.highestWeight κ (hκ.trans (Nat.le_succ N))))) = 1 :=
    eval_bideterminant_highestWeight_eq_one (hκ.trans (Nat.le_succ N)) hκn
      (fun a ↦ by rw [hκ_entry]; exact ite_eq_left (Or.inl rfl))
      (Or.inl fun a b hab ↦ by
        rw [hκ_entry]; exact ite_eq_right (by have : (b : ℕ) < a := hab; omega))
  have hγ_entry : ∀ {j : ℕ} (a b : Fin (γ.colLen j)),
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R).submatrix (finRotate (N + 1)).symm id * y)
        (Fin.castLE ((γ.colLen_anti 0 j (Nat.zero_le j)).trans hγ) a)
        (Fin.castLE ((γ.colLen_anti 0 j (Nat.zero_le j)).trans hγn) b) =
        if (a : ℕ) = b ∨ (b : ℕ) + 1 = a then 1 else 0 := fun {j} a b ↦ by
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    set a' : Fin (N + 1) := Fin.castLE ((γ.colLen_anti 0 j (Nat.zero_le j)).trans hγ) a
    rcases Nat.eq_zero_or_pos (a : ℕ) with ha0 | hapos
    · have ha'0 : a' = 0 := Fin.ext ha0
      have hrot : (finRotate (N + 1)).symm a' = Fin.last N := by
        rw [ha'0, finRotate_symm_apply]; exact Fin.ext (by simp)
      simp only [hrot, y, ↓reduceIte, Fin.val_castLE, ha0]; exact if_congr (by omega) rfl rfl
    · have hrot : ((finRotate (N + 1)).symm a' : ℕ) = (a : ℕ) - 1 := by
        rw [finRotate_symm_apply, Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (i := a') hapos.ne'),
          Fin.val_castLE]
      have hne : (finRotate (N + 1)).symm a' ≠ Fin.last N := Fin.ne_of_val_ne <| by
        have haN : (a : ℕ) < N + 1 := a'.isLt; simp only [hrot, Fin.val_last]; omega
      simp only [y, hne, ↓reduceIte, hrot, Fin.val_castLE]; exact if_congr (by omega) rfl rfl
  have hγ_eval : eval (fun p ↦ y p.1 p.2)
      (mvPolynomialMulLeft ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R).submatrix
          (finRotate (N + 1)).symm id)
        (bideterminant R γ hγn (ssytFilling (BoundedSSYT.highestWeight γ hγ)))) = 1 := by
    rw [eval_mvPolynomialMulLeft]
    exact eval_bideterminant_highestWeight_eq_one hγ hγn
      (fun a ↦ by rw [hγ_entry]; exact ite_eq_left (Or.inl rfl))
      (Or.inr fun a b hab ↦ by
        rw [hγ_entry]; exact ite_eq_right (by have : (a : ℕ) < b := hab; omega))
  intro h0
  have hev := congrArg (eval (fun p ↦ y p.1 p.2)) h0
  rw [branchVector_def, map_mul, hγ_eval, hκ_eval, mul_one, map_zero] at hev; exact one_ne_zero hev

/-- **Factorization of `branchVector` into two evaluation Gram polynomials.** Over any commutative
ring `R`, `branchVector R hγ hκ hγn hκn` equals the product of `gramPoly` at the `finRotate`
permutation evaluation vector for `γ` and `gramPoly` at the identity evaluation vector for `κ`. -/
theorem branchVector_eq_gramPoly_mul_gramPoly (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) :
    branchVector R hγ hκ hγn hκn =
      gramPoly R (N + 1) γ hγn (evalVector γ hγ (Equiv.Perm.permMatrix R (finRotate (N + 1)))) *
        gramPoly R (N + 1) κ hκn (evalVector κ (hκ.trans (Nat.le_succ N)) 1) := by
  classical
  have hP : (Equiv.Perm.permMatrix R (finRotate (N + 1)))ᵀ =
      (1 : Matrix _ _ R).submatrix (finRotate (N + 1)).symm id := by
    rw [Matrix.transpose_permMatrix]
    exact PEquiv.toMatrix_toPEquiv_eq _
  rw [branchVector_def, gramPoly_evalVector hγ, hP,
    evalVector_one_eq_single_highestWeight, gramPoly_single_highestWeight]

/-- `branchVector` commutes with base change along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_branchVector {S : Type*} [CommRing S] (φ : R →+* S)
    (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) :
    MvPolynomial.map φ (branchVector R hγ hκ hγn hκn) = branchVector S hγ hκ hγn hκn := by
  have hP : ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R).submatrix
      (finRotate (N + 1)).symm id).map φ =
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) S).submatrix (finRotate (N + 1)).symm id := by
    ext i j
    simp [Matrix.one_apply]
  rw [branchVector_def, branchVector_def, map_mul, map_mvPolynomialMulLeft, hP,
    map_bideterminant, map_bideterminant]

/-- `branchVector` lies in the dual Weyl module of column degrees `γ.rowLen c + κ.rowLen c`. -/
theorem branchVector_mem_dualWeylModule (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) :
    branchVector R hγ hκ hγn hκn ∈
      dualWeylModule R (N + 1) fun c : Fin n ↦ γ.rowLen c + κ.rowLen c := by
  rw [branchVector_def]
  exact SetLike.mul_mem_graded
    (mvPolynomialMulLeft_mem_dualWeylModule _ (bideterminant_mem_dualWeylModule R γ hγn _))
    (bideterminant_mem_dualWeylModule R κ hκn _)

/-- Diagonal torus action on `branchVector`: `mvPolynomialMulLeft (diagonal t)` scales
`branchVector` by `∏ a, t a ^ (γ.rowLen (finRotate (N + 1) a) + κ.rowLen a)`. -/
theorem mvPolynomialMulLeft_diagonal_branchVector (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) (t : Fin (N + 1) → R) :
    mvPolynomialMulLeft (diagonal t) (branchVector R hγ hκ hγn hκn) =
      (∏ a : Fin (N + 1), t a ^ (γ.rowLen (finRotate (N + 1) a) + κ.rowLen a)) •
        branchVector R hγ hκ hγn hκn := by
  rw [branchVector_def]
  set P : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R).submatrix (finRotate (N + 1)).symm id
  have hP : P * diagonal t = diagonal (t ∘ (finRotate (N + 1)).symm) * P := by
    ext i j
    simp only [P, mul_diagonal, diagonal_mul, submatrix_apply, id_eq, Matrix.one_apply,
      Function.comp_apply]
    split_ifs with h <;> simp [h]
  have h1 : mvPolynomialMulLeft (diagonal t) (mvPolynomialMulLeft P
      (bideterminant R γ hγn (ssytFilling (BoundedSSYT.highestWeight γ hγ)))) =
      (∏ a : Fin (N + 1), t a ^ γ.rowLen (finRotate (N + 1) a)) •
        mvPolynomialMulLeft P
          (bideterminant R γ hγn (ssytFilling (BoundedSSYT.highestWeight γ hγ))) := by
    rw [← AlgHom.comp_apply, ← mvPolynomialMulLeft_mul, hP, mvPolynomialMulLeft_mul,
      AlgHom.comp_apply, mvPolynomialMulLeft_diagonal_bideterminant, map_smul]
    congr 1
    simp only [BoundedSSYT.val_highestWeight, SemistandardYoungTableau.content_highestWeight,
      Function.comp_apply]
    exact (Equiv.prod_comp (finRotate (N + 1))
      fun b : Fin (N + 1) ↦ t ((finRotate (N + 1)).symm b) ^ γ.rowLen b).symm.trans
      (Finset.prod_congr rfl fun a _ ↦ by simp)
  have h2 : mvPolynomialMulLeft (diagonal t)
      (bideterminant R κ hκn
        (ssytFilling (BoundedSSYT.highestWeight κ (hκ.trans (Nat.le_succ N))))) =
      (∏ a : Fin (N + 1), t a ^ κ.rowLen a) •
        bideterminant R κ hκn
          (ssytFilling (BoundedSSYT.highestWeight κ (hκ.trans (Nat.le_succ N)))) := by
    rw [mvPolynomialMulLeft_diagonal_bideterminant]
    simp only [BoundedSSYT.val_highestWeight, SemistandardYoungTableau.content_highestWeight]
  rw [map_mul, h1, h2, smul_mul_smul_comm]
  simp only [pow_add, Finset.prod_mul_distrib]

/-- Scaling the last row `Fin.last N` by `s` multiplies `branchVector` by `s ^ γ.rowLen 0`. -/
theorem mvPolynomialMulLeft_diagonal_snoc_branchVector (hγ : γ.colLen 0 ≤ N + 1)
    (hκ : κ.colLen 0 ≤ N) (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) (s : R) :
    mvPolynomialMulLeft (diagonal (Fin.snoc 1 s)) (branchVector R hγ hκ hγn hκn) =
      s ^ γ.rowLen 0 • branchVector R hγ hκ hγn hκn := by
  rw [mvPolynomialMulLeft_diagonal_branchVector]
  congr 1
  have hκN : κ.rowLen N = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr hκ
  rw [Fin.prod_univ_castSucc]
  simp [hκN]

/-- The **branching kernel** at `x : Matrix (Fin N) (Fin N) R` and
`y : Matrix (Fin (N + 1)) (Fin n) R`: the evaluation of `branchVector` at `blockSucc xᵀ * y`. -/
noncomputable def branchKernel (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n)
    (x : Matrix (Fin N) (Fin N) R) (y : Matrix (Fin (N + 1)) (Fin n) R) : R :=
  eval (fun p ↦ y p.fst p.snd)
    (mvPolynomialMulLeft (blockSucc xᵀ) (branchVector R hγ hκ hγn hκn))

/-- Definitional unfolding of `branchKernel`. -/
theorem branchKernel_def (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n)
    (x : Matrix (Fin N) (Fin N) R) (y : Matrix (Fin (N + 1)) (Fin n) R) :
    branchKernel hγ hκ hγn hκn x y =
      eval (fun p ↦ y p.fst p.snd)
        (mvPolynomialMulLeft (blockSucc xᵀ) (branchVector R hγ hκ hγn hκn)) :=
  (rfl)

/-- `branchKernel` commutes with base change along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_branchKernel {S : Type*} [CommRing S] (φ : R →+* S)
    (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n)
    (x : Matrix (Fin N) (Fin N) R) (y : Matrix (Fin (N + 1)) (Fin n) R) :
    φ (branchKernel hγ hκ hγn hκn x y) =
      branchKernel hγ hκ hγn hκn (x.map φ) (y.map φ) := by
  rw [branchKernel_def, branchKernel_def, ← map_branchVector φ, ← Matrix.transpose_map,
    ← map_blockSucc, ← map_mvPolynomialMulLeft φ, MvPolynomial.eval_map,
    ← MvPolynomial.eval₂_id, MvPolynomial.hom_eval₂]
  simp

/-- **Equivariance of `branchKernel` under `GL_N × GL_1`.** Left-multiplying `y` by
`diagonal (Fin.snoc 1 s) * blockSucc g` multiplies `branchKernel` by `s ^ γ.rowLen 0` and
replaces `x` by `gᵀ * x`. -/
theorem branchKernel_mul_blockSucc (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N)
    (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n)
    (g x : Matrix (Fin N) (Fin N) R) (s : R) (y : Matrix (Fin (N + 1)) (Fin n) R) :
    branchKernel hγ hκ hγn hκn x (diagonal (Fin.snoc 1 s) * blockSucc g * y) =
      s ^ γ.rowLen 0 * branchKernel hγ hκ hγn hκn (gᵀ * x) y := by
  have hM : blockSucc xᵀ * (diagonal (Fin.snoc 1 s) * blockSucc g) =
      diagonal (Fin.snoc 1 s) * blockSucc (gᵀ * x)ᵀ := calc
    blockSucc xᵀ * (diagonal (Fin.snoc 1 s) * blockSucc g)
      = (blockSucc xᵀ * diagonal (Fin.snoc 1 s)) * blockSucc g := (Matrix.mul_assoc _ _ _).symm
    _ = (diagonal (Fin.snoc 1 s) * blockSucc xᵀ) * blockSucc g := by
      rw [blockSucc_mul_diagonal_snoc]
    _ = diagonal (Fin.snoc 1 s) * blockSucc (xᵀ * g) := by
      rw [Matrix.mul_assoc, ← blockSucc_mul]
    _ = diagonal (Fin.snoc 1 s) * blockSucc (gᵀ * x)ᵀ := by simp
  rw [branchKernel_def, branchKernel_def, eval_mvPolynomialMulLeft, ← Matrix.mul_assoc, hM,
    ← eval_mvPolynomialMulLeft, mvPolynomialMulLeft_mul, AlgHom.comp_apply,
    mvPolynomialMulLeft_diagonal_snoc_branchVector]
  simp

end DualWeylModule

end TauCeti
