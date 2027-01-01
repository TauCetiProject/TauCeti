/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Vector
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Determinant.BlockSucc
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Integrality
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Basic

/-!
# Construction of integral branching matrices from the branching kernel

Given Young diagrams `γ, κ, ν, κ₀` with `ν.rowLen i = γ.rowLen i + κ.rowLen i`,
`κ₀.rowLen i = (γ.dropRows 1).rowLen i + κ.rowLen i`, `γ.colLen 0 ≤ N`, and `κ.colLen 0 ≤ N`,
suppose `c : ℤ` and `η : BoundedSSYT N κ₀ → ℤ` express `c` times the shifted branching product
`mvPolynomialMulLeft (Equiv.Perm.permMatrix ℤ (finRotate N).symm)ᵀ b_{γ.dropRows 1} * b_κ` as the
Gram polynomial `gramPoly ℤ N κ₀ hκ₀ η` (as supplied by
`TauCeti.DualWeylModule.exists_gramPoly_eq_smul_mvPolynomialMulLeft_mul` in
`DualWeylModule.Branching.Integrality`). This file constructs an integral matrix
`B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ` such that:

* over every commutative ring `T`, evaluating `gramPoly T N κ₀ hκ₀ (B.map (Int.castRingHom T) *ᵥ
  evalVector ν hνn y)` at `x` yields `(c : T) * branchKernel x y`;
* over every commutative ring `T`, the top covector
  `(gramMatrix T N κ₀ *ᵥ evalVector κ₀ hκ₀ 1) ᵥ* B.map (Int.castRingHom T)` expands to
  `(c : T) • branchVector T`;
* over every commutative ring `T`, `B.map (Int.castRingHom T)` is `GL_N × GL_1`-equivariant:
  `B.map (Int.castRingHom T) * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc g)` equals
  `s ^ γ.rowLen 0 • (schurMatrix κ₀ g * B.map (Int.castRingHom T))`.

## Main results

* `TauCeti.DualWeylModule.exists_int_branchingMatrix_poly`: constructs an integral branching
  matrix `B` satisfying `∑ U, gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) • b_U =
  c • mvPolynomialMulLeft (blockSucc Xᵀ) branchVector`.
* `TauCeti.DualWeylModule.eval_gramPoly_mulVec_evalVector_of_poly`: evaluates the polynomial
  identity at arbitrary matrices `x`, `y` over any commutative ring `T` to obtain
  `(c : T) * branchKernel x y`.
* `TauCeti.DualWeylModule.sum_smul_bideterminant_eq_smul_branchVector_of_poly`: deduces the
  `branchVector` top-covector expansion over any commutative ring `T`.
* `TauCeti.DualWeylModule.mul_schurMatrix_diagonal_snoc_blockSucc_of_poly`: deduces
  `GL_N × GL_1`-equivariance over any commutative ring `T`.
* `TauCeti.DualWeylModule.exists_int_branchingMatrix`: packages the existence of `B` with both
  properties over every commutative ring.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), Theorem 8.1.1.

## Provenance

Adapted from `New.GL.exists_eval_detPowToPoly_eq_mul_branchKernel` and
`New.GL.exists_int_branching_of_weylKernel` in `src/Lib/GLn/Branching/IntegralMap.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, formulated in the single-place semistandard-tableau model
`TauCeti.DualWeylModule` and strengthened to arbitrary commutative rings for both the
`branchVector` identity and `GL_N × GL_1`-equivariance.
-/

public section

open Matrix MvPolynomial Finset

namespace TauCeti.DualWeylModule

section KernelEvaluation

/-- Comparison of the `κ`-bideterminant evaluated at `gᵀ * x` and at `blockSucc xᵀ * y`. -/
private theorem eval_bideterminant_highestWeight_transpose_mul {S : Type*} [CommRing S] {N n : ℕ}
    (hNn : N ≤ n) {κ : YoungDiagram} (hκ : κ.colLen 0 ≤ N)
    (x : Matrix (Fin N) (Fin N) S) (y : Matrix (Fin (N + 1)) (Fin n) S) :
    eval (fun p ↦ ((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x) p.fst p.snd)
      (bideterminant S κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ))) =
      eval (fun p ↦ (blockSucc xᵀ * y) p.fst p.snd)
        (bideterminant S κ (hκ.trans hNn)
          (ssytFilling (BoundedSSYT.highestWeight κ (hκ.trans (Nat.le_succ N))))) := by
  rw [bideterminant_eq_prod_range S κ hκ _ (hK := le_rfl),
    bideterminant_eq_prod_range S κ (hκ.trans hNn) _ (hK := le_rfl), map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eval_columnMinor_highestWeight, eval_columnMinor_highestWeight, ← det_transpose]
  congr 1; ext a b
  have hcol := congrFun (Matrix.col_mul_eq_mulVec_col (M := blockSucc xᵀ) (N := y)
    (i := Fin.castLE ((κ.colLen_anti 0 j (Nat.zero_le j)).trans (hκ.trans hNn)) b))
    (Fin.castSucc (Fin.castLE ((κ.colLen_anti 0 j (Nat.zero_le j)).trans hκ) a))
  rw [Matrix.col_apply, Matrix.blockSucc_mulVec, Fin.snoc_castSucc] at hcol
  simp only [Fin.init_def, Matrix.col_apply, mulVec, dotProduct, transpose_apply] at hcol
  simp only [transpose_apply, submatrix_apply]
  have hcast : Fin.castLE ((κ.colLen_anti 0 j (Nat.zero_le j)).trans (hκ.trans (Nat.le_succ N))) a =
      Fin.castSucc (Fin.castLE ((κ.colLen_anti 0 j (Nat.zero_le j)).trans hκ) a) := rfl
  rw [hcast, hcol, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

/-- Comparison of the `γ.dropRows 1`-bideterminant multiplied by `y (Fin.last N, 0) ^ γ.rowLen 0`
with the rotated `γ`-bideterminant on `blockSucc xᵀ * y`. -/
private theorem pow_mul_eval_bideterminant_dropRows_highestWeight {S : Type*} [CommRing S]
    {N n : ℕ} (hNn : N ≤ n) (hn : 0 < n) {γ : YoungDiagram} (hγ : γ.colLen 0 ≤ N)
    (x : Matrix (Fin N) (Fin N) S) (y : Matrix (Fin (N + 1)) (Fin n) S)
    (hy : ∀ j : Fin n, 0 < (j : ℕ) → y (Fin.last N) j = 0) :
    y (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0 *
      eval (fun p ↦ ((Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ *
          ((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x)) p.fst p.snd)
        (bideterminant S (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
          (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
            (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) =
      eval (fun p ↦
          ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) S).submatrix (finRotate (N + 1)).symm id *
            (blockSucc xᵀ * y)) p.fst p.snd)
        (bideterminant S γ (hγ.trans hNn)
          (ssytFilling (BoundedSSYT.highestWeight γ (hγ.trans (Nat.le_succ N))))) := by
  have hrow : (γ.dropRows 1).rowLen 0 ≤ γ.rowLen 0 := by
    rw [YoungDiagram.rowLen_dropRows]; exact γ.rowLen_anti 0 1 (Nat.zero_le 1)
  rw [bideterminant_eq_prod_range S (γ.dropRows 1) _ _ (hK := hrow),
    bideterminant_eq_prod_range S γ _ _ (hK := le_rfl), map_prod, map_prod]
  have hpow : y (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0 =
      ∏ _j ∈ Finset.range (γ.rowLen 0), y (Fin.last N) ⟨0, hn⟩ := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_pos : 0 < γ.colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
  have hcol : γ.colLen j = (γ.dropRows 1).colLen j + 1 := by
    rw [YoungDiagram.colLen_dropRows]; omega
  have hh' : (γ.dropRows 1).colLen j < N := by have := γ.colLen_anti 0 j (Nat.zero_le j); omega
  rw [← PEquiv.toMatrix_toPEquiv_eq (finRotate (N + 1)).symm, ← Equiv.Perm.permMatrix,
    eval_columnMinor_highestWeight, eval_columnMinor_highestWeight,
    ← Matrix.det_reindex_self (finCongr hcol)]
  symm
  refine (det_submatrix_permMatrix_finRotate_symm_mul_blockSucc_mul hNn hn hh' x y hy).trans ?_
  congr 2

/-- Evaluating `gramPoly` on the scaled Schur-translated vector
`(y (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0) • (schurMatrix κ₀ g *ᵥ (Int.castRingHom S ∘ η))` at `x`
yields `(c : S) * branchKernel x y` whenever the last row of `y` vanishes beyond column `0`. -/
private theorem eval_gramPoly_smul_schurMatrix_mulVec_eq_mul_branchKernel {S : Type*} [CommRing S]
    {N n : ℕ} (hNn : N ≤ n) (hn : 0 < n) {γ κ κ₀ : YoungDiagram}
    (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N) (hκ₀N : κ₀.colLen 0 ≤ N)
    {c : ℤ} {η : BoundedSSYT N κ₀ → ℤ}
    (hη : gramPoly ℤ N κ₀ hκ₀N η =
      c • (mvPolynomialMulLeft (Equiv.Perm.permMatrix ℤ (finRotate N).symm)ᵀ
          (bideterminant ℤ (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
            (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
              (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) *
        bideterminant ℤ κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ))))
    (x : Matrix (Fin N) (Fin N) S) (y : Matrix (Fin (N + 1)) (Fin n) S)
    (hy : ∀ j : Fin n, 0 < (j : ℕ) → y (Fin.last N) j = 0) :
    eval (fun p ↦ x p.fst p.snd)
        (gramPoly S N κ₀ hκ₀N ((y (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0) •
          (schurMatrix κ₀ (y.submatrix Fin.castSucc (Fin.castLE hNn)) *ᵥ
            (Int.castRingHom S ∘ η)))) =
      (c : S) * branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn) x y := by
  have hηS : gramPoly S N κ₀ hκ₀N (Int.castRingHom S ∘ η) =
      (c : S) • (mvPolynomialMulLeft (Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ
          (bideterminant S (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
            (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
              (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) *
        bideterminant S κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ))) := by
    have h := congrArg (MvPolynomial.map (Int.castRingHom S)) hη
    rw [map_gramPoly, map_zsmul, map_mul, map_mvPolynomialMulLeft, transpose_map,
      map_bideterminant, map_bideterminant, ← Int.cast_smul_eq_zsmul S] at h
    rwa [Equiv.Perm.permMatrix, PEquiv.map_toMatrix, ← Equiv.Perm.permMatrix] at h
  have hL : eval (fun p ↦ x p.fst p.snd)
      (gramPoly S N κ₀ hκ₀N ((y (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0) •
        (schurMatrix κ₀ (y.submatrix Fin.castSucc (Fin.castLE hNn)) *ᵥ
          (Int.castRingHom S ∘ η)))) =
      (c : S) * (y (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0 *
        eval (fun p ↦ ((Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ *
            ((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x)) p.fst p.snd)
          (bideterminant S (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
            (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
              (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) *
        eval (fun p ↦ ((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x) p.fst p.snd)
          (bideterminant S κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ)))) := by
    rw [map_smul, gramPoly_schurMatrix_mulVec, hηS]
    simp only [map_smul, map_mul, smul_eval, eval_mvPolynomialMulLeft]
    ring
  have hR : branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn) x y =
      eval (fun p ↦
          ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) S).submatrix (finRotate (N + 1)).symm id *
            (blockSucc xᵀ * y)) p.fst p.snd)
        (bideterminant S γ (hγ.trans hNn)
          (ssytFilling (BoundedSSYT.highestWeight γ (hγ.trans (Nat.le_succ N))))) *
      eval (fun p ↦ (blockSucc xᵀ * y) p.fst p.snd)
        (bideterminant S κ (hκ.trans hNn)
          (ssytFilling (BoundedSSYT.highestWeight κ (hκ.trans (Nat.le_succ N))))) := by
    simp only [branchKernel_def, branchVector_def, map_mul, eval_mvPolynomialMulLeft]
  rw [hL, hR, pow_mul_eval_bideterminant_dropRows_highestWeight hNn hn hγ x y hy,
    eval_bideterminant_highestWeight_transpose_mul hNn hκ x y]

end KernelEvaluation

section IntegralBranching

/-- Base change for `mvPolynomialMulLeft (blockSucc xᵀ) (branchVector ...)`. -/
private theorem map_mvPolynomialMulLeft_blockSucc_branchVector {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) {N n : ℕ} (hNn : N ≤ n) {γ κ : YoungDiagram}
    (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N) (x : Matrix (Fin N) (Fin N) R) :
    MvPolynomial.map φ (mvPolynomialMulLeft (blockSucc xᵀ)
        (branchVector R (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn))) =
      mvPolynomialMulLeft (blockSucc (x.map φ)ᵀ)
        (branchVector S (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)) := by
  rw [map_mvPolynomialMulLeft, map_branchVector, map_blockSucc (map_zero φ) (map_one φ),
    transpose_map]

/-- Extracting the shifted monomial coefficient of `c * branchKernel` on the cleared variable
matrix recovers `eval x (fPoly.coeff δ)`. -/
private theorem coeff_branchKernel_ite_mul_sub_mul_eq {N n : ℕ} (hNn : N ≤ n) (hn : 0 < n)
    {γ κ : YoungDiagram} (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N) (c : ℤ)
    (x : Fin N × Fin N → ℤ) (δ : Fin (N + 1) × Fin n →₀ ℕ) :
    ((c : MvPolynomial (Fin (N + 1) × Fin n) ℤ) *
      branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)
        ((Matrix.of (Function.curry x)).map
          (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ)))
        (Matrix.of fun i j ↦ if j = ⟨0, hn⟩ then X (i, j)
          else X (Fin.last N, ⟨0, hn⟩) * X (i, j) - X (Fin.last N, j) * X (i, ⟨0, hn⟩))).coeff
      (Finsupp.single (Fin.last N, ⟨0, hn⟩)
          (∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (γ.rowLen j + κ.rowLen j)) + δ) =
      eval x ((c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
        (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
          (hγ.trans hNn) (hκ.trans hNn))).coeff δ) := by
  set S := MvPolynomial (Fin (N + 1) × Fin n) ℤ
  let Xm : Matrix (Fin N) (Fin N) ℤ := Matrix.of (Function.curry x)
  have hclear := aeval_ite_mul_sub_mul_eq_pow_mul_aeval_of_mem_dualWeylModule hn (R := ℤ) (S := S)
    (mvPolynomialMulLeft_mem_dualWeylModule (blockSucc Xmᵀ)
      (branchVector_mem_dualWeylModule (R := ℤ) (hγ.trans (Nat.le_succ N)) hκ
        (hγ.trans hNn) (hκ.trans hNn))) X
  rw [aeval_def, aeval_def, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S),
    eval₂_eq_eval_map, eval₂_eq_eval_map,
    map_mvPolynomialMulLeft_blockSucc_branchVector (Int.castRingHom S) hNn hγ hκ Xm] at hclear
  have hbk : branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)
        (Xm.map (Int.castRingHom S)) (Matrix.of fun i j ↦ if j = ⟨0, hn⟩ then X (i, j)
          else X (Fin.last N, ⟨0, hn⟩) * X (i, j) - X (Fin.last N, j) * X (i, ⟨0, hn⟩)) =
      (monomial (Finsupp.single (Fin.last N, ⟨0, hn⟩)
        (∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (γ.rowLen j + κ.rowLen j))) 1 : S) *
        branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)
          (Xm.map (Int.castRingHom S)) (mvPolynomialX (Fin (N + 1)) (Fin n) ℤ) := by
    rw [← X_pow_eq_monomial]; simpa [branchKernel_def, mvPolynomialX_apply] using hclear
  rw [hbk, mul_left_comm, coeff_monomial_mul, one_mul]
  have hXmap : (mvPolynomialX (Fin N) (Fin N) ℤ).map (eval x) = Xm := by
    simpa [Xm, RingHom.mapMatrix_apply] using Matrix.mvPolynomialX_mapMatrix_eval Xm
  have hevX : eval (fun p ↦ (mvPolynomialX (Fin (N + 1)) (Fin n) ℤ) p.fst p.snd)
      (mvPolynomialMulLeft (blockSucc (Xm.map (Int.castRingHom S))ᵀ)
        (branchVector S (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn))) =
      mvPolynomialMulLeft (blockSucc Xmᵀ)
        (branchVector ℤ (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)) := by
    rw [← map_mvPolynomialMulLeft_blockSucc_branchVector (Int.castRingHom S) hNn hγ hκ Xm,
      eval_map, RingHom.ext_int (Int.castRingHom S) C]
    have hXfun : (fun p : Fin (N + 1) × Fin n ↦
        (mvPolynomialX (Fin (N + 1)) (Fin n) ℤ) p.fst p.snd) = X := by
      ext p; simp [mvPolynomialX_apply]
    rw [hXfun, eval₂_eta]
  have hf_ev : MvPolynomial.map (eval x) (c • mvPolynomialMulLeft
      (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
      (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
        (hγ.trans hNn) (hκ.trans hNn))) =
      (c : S) * branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)
        (Xm.map (Int.castRingHom S)) (mvPolynomialX (Fin (N + 1)) (Fin n) ℤ) := by
    rw [map_zsmul, map_mvPolynomialMulLeft_blockSucc_branchVector (eval x) hNn hγ hκ, hXmap,
      zsmul_eq_mul, branchKernel_def, hevX]
  rw [← hf_ev, coeff_map]

private theorem coeff_smul_mvPolynomialMulLeft_branchVector_mem_range_gramPoly {N n : ℕ}
    (hNn : N ≤ n) {γ κ κ₀ : YoungDiagram}
    (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N) (hκ₀N : κ₀.colLen 0 ≤ N)
    {c : ℤ} {η : BoundedSSYT N κ₀ → ℤ}
    (hη : gramPoly ℤ N κ₀ hκ₀N η =
      c • (mvPolynomialMulLeft (Equiv.Perm.permMatrix ℤ (finRotate N).symm)ᵀ
          (bideterminant ℤ (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
            (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
              (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) *
        bideterminant ℤ κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ))))
    (δ : Fin (N + 1) × Fin n →₀ ℕ) :
    (c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
      (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
        (hγ.trans hNn) (hκ.trans hNn))).coeff δ ∈
      (gramPoly ℤ N κ₀ hκ₀N).range.toAddSubgroup := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hN0 : N = 0 := by omega
    subst hN0
    refine ⟨η, ?_⟩
    have hδ : δ = 0 := Subsingleton.elim _ _
    subst hδ
    rw [hη, branchVector_def,
      bideterminant_eq_one_of_colLen_eq_zero _ _ _ _
        (Nat.le_zero.mp (YoungDiagram.colLen_dropRows_le (n := 0) (by omega))),
      bideterminant_eq_one_of_colLen_eq_zero _ _ _ _ (Nat.le_zero.mp hγ),
      bideterminant_eq_one_of_colLen_eq_zero _ _ _ _ (Nat.le_zero.mp hκ),
      bideterminant_eq_one_of_colLen_eq_zero _ _ _ _ (Nat.le_zero.mp hκ)]
    simp only [map_one, mul_one]
    have h1 : (c • 1 : MvPolynomial (Fin 1 × Fin 0) (MvPolynomial (Fin 0 × Fin 0) ℤ)) =
        C (c • 1) := by simp
    rw [h1, coeff_C]; simp
  · set S := MvPolynomial (Fin (N + 1) × Fin n) ℤ
    let yClear : Matrix (Fin (N + 1)) (Fin n) S := Matrix.of fun i j ↦
      if j = ⟨0, hn⟩ then X (i, j)
      else X (Fin.last N, ⟨0, hn⟩) * X (i, j) - X (Fin.last N, j) * X (i, ⟨0, hn⟩)
    have hyClear : ∀ j : Fin n, 0 < (j : ℕ) → yClear (Fin.last N) j = 0 := fun j hj ↦ by
      simp [yClear, Fin.ext_iff, hj.ne', mul_comm]
    let θ : BoundedSSYT N κ₀ → S := (yClear (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0) •
      (schurMatrix κ₀ (yClear.submatrix Fin.castSucc (Fin.castLE hNn)) *ᵥ (Int.castRingHom S ∘ η))
    let μ : Fin (N + 1) × Fin n →₀ ℕ :=
      Finsupp.single (Fin.last N, ⟨0, hn⟩)
        (∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (γ.rowLen j + κ.rowLen j))
    refine ⟨fun i ↦ (θ i).coeff (μ + δ), MvPolynomial.funext fun x ↦ ?_⟩
    have hCx : (fun p : Fin N × Fin N ↦ ((Matrix.of (Function.curry x)).map
        (Int.castRingHom S)) p.fst p.snd) = C ∘ x := by
      ext p; simp [RingHom.ext_int (Int.castRingHom S) C]
    rw [← coeff_eval_gramPoly_C hκ₀N θ x (μ + δ), ← hCx,
      eval_gramPoly_smul_schurMatrix_mulVec_eq_mul_branchKernel hNn hn hγ hκ hκ₀N hη
        ((Matrix.of (Function.curry x)).map (Int.castRingHom S)) yClear hyClear,
      coeff_branchKernel_ite_mul_sub_mul_eq hNn hn hγ hκ c x δ]

/-- **Construction of the integral branching matrix (polynomial identity).** Given
`hNn : N ≤ n`, `hν : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i`, column-length bounds `hγ`, `hκ`,
`hκ₀N`, `hνn`, and an integral vector `η` satisfying `hη`, there exists an integral matrix
`B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ` such that
`∑ U, gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) • b_U =
  c • mvPolynomialMulLeft (blockSucc Xᵀ) branchVector`. -/
theorem exists_int_branchingMatrix_poly {N n : ℕ} (hNn : N ≤ n)
    {γ κ ν κ₀ : YoungDiagram} (hν : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i)
    (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N) (hκ₀N : κ₀.colLen 0 ≤ N)
    (hνn : ν.colLen 0 ≤ n) {c : ℤ} {η : BoundedSSYT N κ₀ → ℤ}
    (hη : gramPoly ℤ N κ₀ hκ₀N η =
      c • (mvPolynomialMulLeft (Equiv.Perm.permMatrix ℤ (finRotate N).symm)ᵀ
          (bideterminant ℤ (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
            (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
              (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) *
        bideterminant ℤ κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ)))) :
    ∃ B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ,
      ∑ U : BoundedSSYT (N + 1) ν,
          gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) •
            bideterminant (MvPolynomial (Fin N × Fin N) ℤ) ν hνn (ssytFilling U) =
        c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
          (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
            (hγ.trans hNn) (hκ.trans hNn)) := by
  classical
  let R := MvPolynomial (Fin N × Fin N) ℤ
  let fPoly : MvPolynomial (Fin (N + 1) × Fin n) R :=
    c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
      (branchVector R (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn))
  have hdeg : (fun s : Fin n ↦ γ.rowLen s + κ.rowLen s) = fun s : Fin n ↦ ν.rowLen s :=
    funext fun s ↦ (hν s).symm
  have hfPoly_mem : fPoly ∈ dualWeylModule R (N + 1) (fun s : Fin n ↦ ν.rowLen s) :=
    Submodule.smul_of_tower_mem _ c (mvPolynomialMulLeft_mem_dualWeylModule _
      (hdeg ▸ branchVector_mem_dualWeylModule (R := R) (hγ.trans (Nat.le_succ N)) hκ
        (hγ.trans hNn) (hκ.trans hNn)))
  let coords : BoundedSSYT (N + 1) ν → R :=
    fun U ↦ (standardBasis R (N + 1) hνn).repr ⟨fPoly, hfPoly_mem⟩ U
  have hcoords_sum :
      ∑ U : BoundedSSYT (N + 1) ν, coords U • bideterminant R ν hνn (ssytFilling U) = fPoly :=
    sum_standardBasis_repr_smul hνn hfPoly_mem
  have hcoords_mem : ∀ U, ∃ b : BoundedSSYT N κ₀ → ℤ, gramPoly ℤ N κ₀ hκ₀N b = coords U := fun U ↦
    AddSubgroup.mem_of_forall_coeff_sum_smul_bideterminant_mem
      (gramPoly ℤ N κ₀ hκ₀N).range.toAddSubgroup hνn
      (fun δ ↦ hcoords_sum.symm ▸
        coeff_smul_mvPolynomialMulLeft_branchVector_mem_range_gramPoly hNn hγ hκ hκ₀N hη δ) U
  choose Bcol hBcol using hcoords_mem
  refine ⟨(Matrix.of Bcol)ᵀ, ?_⟩
  simpa only [transpose_apply, Matrix.of_apply, hBcol] using hcoords_sum

/-- Evaluating an integral `gramPoly` column `B · U` along `Int.castRingHom T` and `x` yields the
`U`-th entry of `(evalVector κ₀ hκ₀N x ᵥ* gramMatrix T N κ₀) ᵥ* B.map (Int.castRingHom T)`. -/
private theorem eval₂Hom_intCastRingHom_gramPoly_col {T : Type*} [CommRing T] {N : ℕ}
    {κ₀ ν : YoungDiagram} (hκ₀N : κ₀.colLen 0 ≤ N)
    (B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ)
    (x : Matrix (Fin N) (Fin N) T) (U : BoundedSSYT (N + 1) ν) :
    eval₂Hom (Int.castRingHom T) (fun p ↦ x p.fst p.snd) (gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U)) =
      ((evalVector κ₀ hκ₀N x ᵥ* gramMatrix T N κ₀) ᵥ* B.map (Int.castRingHom T)) U := by
  rw [coe_eval₂Hom, eval₂_eq_eval_map, map_gramPoly, eval_gramPoly, Matrix.dotProduct_mulVec]
  simp only [vecMul, dotProduct, Matrix.map_apply, Function.comp_apply]

/-- Evaluating the polynomial identity of `exists_int_branchingMatrix_poly` at matrices `x` and `y`
over an arbitrary commutative ring `T`. -/
theorem eval_gramPoly_mulVec_evalVector_of_poly {T : Type*} [CommRing T] {N n : ℕ}
    (hNn : N ≤ n) {γ κ ν κ₀ : YoungDiagram} (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N)
    (hκ₀N : κ₀.colLen 0 ≤ N) (hνn : ν.colLen 0 ≤ n) {c : ℤ}
    {B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ}
    (hB : ∑ U : BoundedSSYT (N + 1) ν,
        gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) •
          bideterminant (MvPolynomial (Fin N × Fin N) ℤ) ν hνn (ssytFilling U) =
      c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
        (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
          (hγ.trans hNn) (hκ.trans hNn)))
    (x : Matrix (Fin N) (Fin N) T) (y : Matrix (Fin (N + 1)) (Fin n) T) :
    eval (fun p ↦ x p.fst p.snd) (gramPoly T N κ₀ hκ₀N
        (B.map (Int.castRingHom T) *ᵥ evalVector ν hνn y)) =
      (c : T) * branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn) x y := by
  let φ : MvPolynomial (Fin N × Fin N) ℤ →+* T :=
    eval₂Hom (Int.castRingHom T) (fun p ↦ x p.fst p.snd)
  have hev := congrArg (eval₂ φ (fun p ↦ y p.fst p.snd)) hB
  have hL : eval₂ φ (fun p ↦ y p.fst p.snd)
      (∑ U : BoundedSSYT (N + 1) ν,
        gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) •
          bideterminant (MvPolynomial (Fin N × Fin N) ℤ) ν hνn (ssytFilling U)) =
      eval (fun p ↦ x p.fst p.snd) (gramPoly T N κ₀ hκ₀N
        (B.map (Int.castRingHom T) *ᵥ evalVector ν hνn y)) := by
    have hbid (U : BoundedSSYT (N + 1) ν) :
        eval₂ φ (fun p ↦ y p.fst p.snd)
          (bideterminant (MvPolynomial (Fin N × Fin N) ℤ) ν hνn (ssytFilling U)) =
        evalVector ν hνn y U := by
      rw [← eval_map, map_bideterminant, evalVector_apply]
    rw [eval₂_sum, eval_gramPoly, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    simp only [smul_eq_C_mul, eval₂_mul, eval₂_C, hbid, φ,
      eval₂Hom_intCastRingHom_gramPoly_col hκ₀N B x, dotProduct]
  have hR : eval₂ φ (fun p ↦ y p.fst p.snd)
      (c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
        (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
          (hγ.trans hNn) (hκ.trans hNn))) =
      (c : T) * branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn) x y := by
    have hX : (mvPolynomialX (Fin N) (Fin N) ℤ).map φ = x :=
      Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom T) x
    rw [← eval_map, map_zsmul, map_mvPolynomialMulLeft_blockSucc_branchVector φ hNn hγ hκ, hX,
      ← Int.cast_smul_eq_zsmul T, smul_eval, branchKernel_def]
  rw [← hL, hev, hR]

/-- From the polynomial branching identity, the top covector `(G_{κ₀} *ᵥ ev_1) ᵥ* B` expands to
`c • branchVector` over every commutative ring `T`. -/
theorem sum_smul_bideterminant_eq_smul_branchVector_of_poly {T : Type*} [CommRing T] {N n : ℕ}
    (hNn : N ≤ n) {γ κ ν κ₀ : YoungDiagram} (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N)
    (hκ₀N : κ₀.colLen 0 ≤ N) (hνn : ν.colLen 0 ≤ n) {c : ℤ}
    {B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ}
    (hB : ∑ U : BoundedSSYT (N + 1) ν,
        gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) •
          bideterminant (MvPolynomial (Fin N × Fin N) ℤ) ν hνn (ssytFilling U) =
      c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
        (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
          (hγ.trans hNn) (hκ.trans hNn))) :
    ∑ U, ((gramMatrix T N κ₀ *ᵥ evalVector κ₀ hκ₀N (1 : Matrix (Fin N) (Fin N) T)) ᵥ*
        B.map (Int.castRingHom T)) U • bideterminant T ν hνn (ssytFilling U) =
      (c : T) • branchVector T (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn) := by
  let φ : MvPolynomial (Fin N × Fin N) ℤ →+* T :=
    eval₂Hom (Int.castRingHom T) (fun p ↦ (1 : Matrix (Fin N) (Fin N) T) p.fst p.snd)
  have h1 := congrArg (MvPolynomial.map φ) hB
  have hX : (mvPolynomialX (Fin N) (Fin N) ℤ).map φ = (1 : Matrix (Fin N) (Fin N) T) :=
    Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom T) (1 : Matrix (Fin N) (Fin N) T)
  rw [map_sum, map_zsmul, map_mvPolynomialMulLeft_blockSucc_branchVector φ hNn hγ hκ, hX,
    transpose_one, blockSucc_one, mvPolynomialMulLeft_one, AlgHom.id_apply, zsmul_eq_mul] at h1
  have hL : ∑ U : BoundedSSYT (N + 1) ν,
      (MvPolynomial.map φ) (gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) •
        bideterminant (MvPolynomial (Fin N × Fin N) ℤ) ν hνn (ssytFilling U)) =
      ∑ U, ((gramMatrix T N κ₀ *ᵥ evalVector κ₀ hκ₀N (1 : Matrix (Fin N) (Fin N) T)) ᵥ*
          B.map (Int.castRingHom T)) U • bideterminant T ν hνn (ssytFilling U) := by
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [smul_eq_C_mul, map_mul, map_C, map_bideterminant, ← smul_eq_C_mul]
    congr 1
    rw [eval₂Hom_intCastRingHom_gramPoly_col hκ₀N B (1 : Matrix (Fin N) (Fin N) T) U,
      ← Matrix.mulVec_transpose (gramMatrix T N κ₀),
      transpose_gramMatrix (R := T) (N := N) (μ := κ₀)]
  rw [hL] at h1
  simpa only [smul_eq_C_mul, map_intCast] using h1

private theorem map_mul_schurMatrix_diagonal_snoc_blockSucc {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {N : ℕ} {κ₀ ν : YoungDiagram}
    (B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ)
    (G : Matrix (Fin N) (Fin N) R) (s : R) :
    (B.map (Int.castRingHom R) * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc G)).map φ =
      B.map (Int.castRingHom S) *
        schurMatrix ν (diagonal (Fin.snoc 1 (φ s)) * blockSucc (G.map φ)) := by
  rw [Matrix.map_mul, Matrix.map_map_intCastRingHom φ B, ← schurMatrix_map, Matrix.map_mul,
    Matrix.diagonal_map (map_zero φ), map_blockSucc (map_zero φ) (map_one φ)]
  congr 3
  exact congrArg diagonal ((Fin.comp_snoc φ 1 s).trans (by rw [map_comp_one]))

private theorem map_smul_schurMatrix_mul {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {N : ℕ} {κ₀ ν : YoungDiagram} (k : ℕ)
    (B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ)
    (G : Matrix (Fin N) (Fin N) R) (s : R) :
    (s ^ k • (schurMatrix κ₀ G * B.map (Int.castRingHom R))).map φ =
      (φ s) ^ k • (schurMatrix κ₀ (G.map φ) * B.map (Int.castRingHom S)) := by
  rw [Matrix.map_smul' _ _ _ (map_mul φ), map_pow, Matrix.map_mul, ← schurMatrix_map,
    Matrix.map_map_intCastRingHom φ B]

/-- From the polynomial branching identity, `B` is `GL_N × GL_1`-equivariant over every
commutative ring `T`. -/
theorem mul_schurMatrix_diagonal_snoc_blockSucc_of_poly {T : Type*} [CommRing T] {N n : ℕ}
    (hNn : N ≤ n) {γ κ ν κ₀ : YoungDiagram} (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N)
    (hκ₀N : κ₀.colLen 0 ≤ N) (hνn : ν.colLen 0 ≤ n) {c : ℤ}
    {B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ}
    (hB : ∑ U : BoundedSSYT (N + 1) ν,
        gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) •
          bideterminant (MvPolynomial (Fin N × Fin N) ℤ) ν hνn (ssytFilling U) =
      c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
        (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
          (hγ.trans hNn) (hκ.trans hNn)))
    (g : Matrix (Fin N) (Fin N) T) (s : T) :
    B.map (Int.castRingHom T) * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc g) =
      s ^ γ.rowLen 0 • (schurMatrix κ₀ g * B.map (Int.castRingHom T)) := by
  let P := MvPolynomial (Fin N × Fin N ⊕ Unit) ℤ
  let G : Matrix (Fin N) (Fin N) P := Matrix.of fun i j ↦ X (Sum.inl (i, j))
  let sX : P := X (Sum.inr ())
  have hP : B.map (Int.castRingHom P) * schurMatrix ν (diagonal (Fin.snoc 1 sX) * blockSucc G) =
      sX ^ γ.rowLen 0 • (schurMatrix κ₀ G * B.map (Int.castRingHom P)) := by
    let ι : P →+* FractionRing P := algebraMap P (FractionRing P)
    have hK : (B.map (Int.castRingHom (FractionRing P)) *
        schurMatrix ν (diagonal (Fin.snoc 1 (ι sX)) * blockSucc (G.map ι))).mulVecLin =
        ((ι sX) ^ γ.rowLen 0 •
          (schurMatrix κ₀ (G.map ι) * B.map (Int.castRingHom (FractionRing P)))).mulVecLin := by
      refine LinearMap.ext_on_range
        (span_range_algebraMap_evalVector_eq_top (R := P) hνn) fun y ↦ ?_
      refine gramPoly_injective hκ₀N (MvPolynomial.funext fun x ↦ ?_)
      let xm : Matrix (Fin N) (Fin N) (FractionRing P) := Matrix.of (Function.curry x)
      have hxm : x = fun p ↦ xm p.fst p.snd := funext fun ⟨i, j⟩ ↦ by simp [xm]
      rw [hxm]
      simp only [LinearMap.smul_apply, mulVecLin_apply,
        ← evalVector_map ν hνn (algebraMap P (FractionRing P)) y, ← mulVec_mulVec,
        schurMatrix_mulVec_evalVector, map_smul, gramPoly_schurMatrix_mulVec, smul_eval,
        eval_mvPolynomialMulLeft]
      rw [eval_gramPoly_mulVec_evalVector_of_poly hNn hγ hκ hκ₀N hνn hB xm _,
        eval_gramPoly_mulVec_evalVector_of_poly hNn hγ hκ hκ₀N hνn hB _ _,
        branchKernel_mul_blockSucc, mul_left_comm]
    refine Matrix.map_injective (IsFractionRing.injective P (FractionRing P)) ?_
    dsimp only
    rw [map_mul_schurMatrix_diagonal_snoc_blockSucc ι, map_smul_schurMatrix_mul ι]
    exact Matrix.mulVecLin_injective hK
  let ev : P →+* T :=
    eval₂Hom (Int.castRingHom T) (Sum.elim (fun p : Fin N × Fin N ↦ g p.fst p.snd) fun _ ↦ s)
  have hG : G.map ev = g := by
    ext i j; exact eval₂Hom_X' (Int.castRingHom T) _ (Sum.inl (i, j))
  have hs : ev sX = s := eval₂Hom_X' (Int.castRingHom T) _ (Sum.inr ())
  have hT := congrArg (Matrix.map · ev) hP
  rwa [map_mul_schurMatrix_diagonal_snoc_blockSucc ev, map_smul_schurMatrix_mul ev, hG, hs] at hT

/-- **Existence of an integral branching matrix.** Under the hypotheses of
`exists_int_branchingMatrix_poly`, there exists an integral matrix
`B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ` such that over every commutative ring `T`:
1. the top covector `(gramMatrix T N κ₀ *ᵥ evalVector κ₀ hκ₀N 1) ᵥ* B.map (Int.castRingHom T)`
   expands to `(c : T) • branchVector T`;
2. for every `g : Matrix (Fin N) (Fin N) T` and `s : T`,
   `B.map (Int.castRingHom T) * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc g)` equals
   `s ^ γ.rowLen 0 • (schurMatrix κ₀ g * B.map (Int.castRingHom T))`. -/
theorem exists_int_branchingMatrix.{u} {N n : ℕ} (hNn : N ≤ n)
    {γ κ ν κ₀ : YoungDiagram} (hν : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i)
    (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N) (hκ₀N : κ₀.colLen 0 ≤ N)
    (hνn : ν.colLen 0 ≤ n) {c : ℤ} {η : BoundedSSYT N κ₀ → ℤ}
    (hη : gramPoly ℤ N κ₀ hκ₀N η =
      c • (mvPolynomialMulLeft (Equiv.Perm.permMatrix ℤ (finRotate N).symm)ᵀ
          (bideterminant ℤ (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
            (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
              (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) *
        bideterminant ℤ κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ)))) :
    ∃ B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ,
      (∀ (T : Type u) [CommRing T],
        ∑ U, ((gramMatrix T N κ₀ *ᵥ evalVector κ₀ hκ₀N (1 : Matrix (Fin N) (Fin N) T)) ᵥ*
            B.map (Int.castRingHom T)) U • bideterminant T ν hνn (ssytFilling U) =
          (c : T) • branchVector T (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)) ∧
      (∀ (T : Type u) [CommRing T] (g : Matrix (Fin N) (Fin N) T) (s : T),
        B.map (Int.castRingHom T) * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc g) =
          s ^ γ.rowLen 0 • (schurMatrix κ₀ g * B.map (Int.castRingHom T))) := by
  obtain ⟨B, hB⟩ := exists_int_branchingMatrix_poly hNn hν hγ hκ hκ₀N hνn hη
  exact ⟨B, fun T _ ↦ sum_smul_bideterminant_eq_smul_branchVector_of_poly hNn hγ hκ hκ₀N hνn hB,
    fun T _ g s ↦ mul_schurMatrix_diagonal_snoc_blockSucc_of_poly hNn hγ hκ hκ₀N hνn hB g s⟩

end IntegralBranching

end TauCeti.DualWeylModule
