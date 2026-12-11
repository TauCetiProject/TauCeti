/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Vector
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Integrality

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

* over every commutative ring `T`, `B` intertwines `evalVector` with `c * branchKernel`;
* over every commutative ring `T`, the top covector
  `(gramMatrix T N κ₀ *ᵥ evalVector κ₀ hκ₀ 1) ᵥ* B.map _` expands to `c • branchVector`;
* over every commutative ring `T`, `B` is `GL_N × GL_1`-equivariant:
  `B * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc g)` equals
  `s ^ γ.rowLen 0 • (schurMatrix κ₀ g * B)`.

## Main results

* `TauCeti.DualWeylModule.aeval_clearLastRow_of_mem_dualWeylModule`: clearing the last row beyond
  column `0` by elementary column operations multiplies any `f ∈ dualWeylModule R (N + 1) d` by a
  power of the `(Fin.last N, 0)` entry.
* `TauCeti.DualWeylModule.det_submatrix_finRotate_blockSucc_mul`: cofactor expansion along the
  last row of a single column minor of `γ` on `blockSucc xᵀ * y`.
* `TauCeti.DualWeylModule.eval_gramPoly_schurMatrix_mulVec_eq_mul_branchKernel`: on matrices `y`
  whose last row vanishes beyond column `0`, `gramPoly` of the `schurMatrix`-translated vector
  equals `c * branchKernel`.
* `TauCeti.DualWeylModule.exists_int_branchingMatrix_poly`: constructs the integral branching
  matrix `B` satisfying the polynomial `branchVector` expansion.
* `TauCeti.DualWeylModule.eval_gramPoly_mulVec_evalVector_of_poly`: evaluates the polynomial
  identity at arbitrary matrices `x`, `y` over any commutative ring `T`.
* `TauCeti.DualWeylModule.sum_vecMul_gramMatrix_mulVec_evalVector_one_of_poly`: deduces the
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

section ClearLastRow

/-- Clearing the last row `Fin.last N` of an `(N + 1) × n` matrix `M` in columns `t ≠ 0` by
scaling column `t` by `M (Fin.last N, 0)` and subtracting `M (Fin.last N, t)` times column `0`
multiplies any `f ∈ dualWeylModule R (N + 1) d` by `M (Fin.last N, 0) ^ (∑ j ∈ univ.erase 0, d j)`.
-/
theorem aeval_clearLastRow_of_mem_dualWeylModule {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {N n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    {f : MvPolynomial (Fin (N + 1) × Fin n) R} (hf : f ∈ dualWeylModule R (N + 1) d)
    (M : Fin (N + 1) × Fin n → S) :
    aeval (fun p : Fin (N + 1) × Fin n ↦
        if p.snd = ⟨0, hn⟩ then M p
        else M (Fin.last N, ⟨0, hn⟩) * M p - M (Fin.last N, p.snd) * M (p.fst, ⟨0, hn⟩)) f =
      M (Fin.last N, ⟨0, hn⟩) ^ (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, d j) * aeval M f := by
  classical
  let z0 : Fin n := ⟨0, hn⟩
  have hstep (s : Finset (Fin n)) (hs : z0 ∉ s) :
      aeval (fun p : Fin (N + 1) × Fin n ↦
          if p.snd ∈ s then M (Fin.last N, z0) * M p - M (Fin.last N, p.snd) * M (p.fst, z0)
          else M p) f =
        M (Fin.last N, z0) ^ (∑ j ∈ s, d j) * aeval M f := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s hts ih =>
      have ht0 : z0 < t := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _))
        (fun h ↦ hs (h ▸ Finset.mem_insert_self t s))
      have hs0 : z0 ∉ s := fun h ↦ hs (Finset.mem_insert_of_mem h)
      let Ms : Fin (N + 1) × Fin n → S := fun p ↦
        if p.snd ∈ s then M (Fin.last N, z0) * M p - M (Fin.last N, p.snd) * M (p.fst, z0) else M p
      let Ms' : Fin (N + 1) × Fin n → S := fun p ↦
        (if p.snd = t then M (Fin.last N, z0) else 1) * Ms p
      have hadd := aeval_add_ite_mul_eq_aeval (columnOperation_eq_C hf ht0) Ms' (-M (Fin.last N, t))
      have hscale := aeval_ite_mul_eq_pow_mul_aeval (t := t)
        (fun _ hm ↦ sum_apply_eq_of_mem_support hf hm t) Ms (M (Fin.last N, z0))
      have hfun : (fun p : Fin (N + 1) × Fin n ↦
          Ms' p + if p.snd = t then -M (Fin.last N, t) * Ms' (p.fst, z0) else 0) =
          fun p ↦ if p.snd ∈ insert t s then
            M (Fin.last N, z0) * M p - M (Fin.last N, p.snd) * M (p.fst, z0) else M p := by
        ext p
        by_cases hpt : p.snd = t
        · subst hpt
          simp [Ms', Ms, hts, hs0, ht0.ne, sub_eq_add_neg]
        · simp [Ms', Ms, hpt]
      rw [← hfun, hadd, hscale, ih hs0, Finset.sum_insert hts, pow_add, mul_assoc]
  simpa [Finset.mem_erase, z0] using hstep (Finset.univ.erase z0) (Finset.notMem_erase z0 _)

end ClearLastRow

section KernelEvaluation

/-- Expanding a single column minor of `γ` with rows rotated by `(finRotate (N + 1)).symm` on
`blockSucc xᵀ * y` when the last row of `y` vanishes beyond column `0`. -/
theorem det_submatrix_finRotate_blockSucc_mul {S : Type*} [CommRing S] {N n h' : ℕ}
    (hNn : N ≤ n) (hn : 0 < n) (hh' : h' < N)
    (x : Matrix (Fin N) (Fin N) S) (y : Matrix (Fin (N + 1)) (Fin n) S)
    (hy : ∀ j : Fin n, 0 < (j : ℕ) → y (Fin.last N) j = 0) :
    (((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) S).submatrix (finRotate (N + 1)).symm id *
        (blockSucc xᵀ * y)).submatrix
      (fun a : Fin (h' + 1) ↦ ⟨a.val, by omega⟩) (fun b : Fin (h' + 1) ↦ ⟨b.val, by omega⟩)).det =
      y (Fin.last N) ⟨0, hn⟩ *
        (((Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ *
            ((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x)).submatrix
          (fun a : Fin h' ↦ ⟨a.val, by omega⟩) (fun b : Fin h' ↦ ⟨b.val, by omega⟩)).det := by
  set M : Matrix (Fin (h' + 1)) (Fin (h' + 1)) S :=
    ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) S).submatrix (finRotate (N + 1)).symm id *
      (blockSucc xᵀ * y)).submatrix
      (fun a : Fin (h' + 1) ↦ ⟨a.val, by omega⟩) (fun b : Fin (h' + 1) ↦ ⟨b.val, by omega⟩)
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hrot0 : (finRotate (N + 1)).symm ⟨0, Nat.succ_pos N⟩ = Fin.last N := by
    rw [Equiv.symm_apply_eq]; simp
  have hzero (b : Fin h') : M 0 b.succ = 0 := by
    simp only [M, submatrix_apply, Matrix.mul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, id_eq, Fin.val_zero, hrot0,
      Fin.sum_univ_castSucc, blockSucc_last_castSucc,
      hy ⟨b.succ.val, by omega⟩ (Nat.succ_pos _), mul_zero, Finset.sum_const_zero, add_zero]
  have h00 : M 0 0 = y (Fin.last N) ⟨0, hn⟩ := by
    simp only [M, submatrix_apply, Matrix.mul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, id_eq, Fin.val_zero, hrot0,
      Fin.sum_univ_castSucc, blockSucc_last_castSucc, blockSucc_last_last, Finset.sum_const_zero,
      zero_add]
  simp only [hzero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, h00]
  congr 1; rw [← det_transpose]; congr 1; ext a b
  have hrot1 : (finRotate (N + 1)).symm ⟨b.val + 1, by omega⟩ = Fin.castSucc ⟨b.val, by omega⟩ := by
    rw [Equiv.symm_apply_eq]; ext
    have hlt : Fin.castSucc (⟨b.val, by omega⟩ : Fin N) < Fin.last N :=
      Fin.castSucc_lt_last (⟨b.val, by omega⟩ : Fin N)
    simpa [Fin.val_castSucc] using (Fin.val_add_one_of_lt hlt).symm
  have hrot2 : finRotate N ⟨a.val, by omega⟩ = ⟨a.val + 1, by omega⟩ := by
    cases N with
    | zero => omega
    | succ m =>
      have hlt : (⟨a.val, by omega⟩ : Fin (m + 1)) < Fin.last m := by simp [Fin.lt_def]; omega
      ext; simpa using Fin.val_add_one_of_lt hlt
  simp only [M, transpose_apply, submatrix_apply, Matrix.mul_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, id_eq, Fin.succAbove_zero,
    Fin.val_succ, hrot1, Fin.sum_univ_castSucc, blockSucc_castSucc_castSucc,
    blockSucc_castSucc_last, add_zero, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  have hhc (c : Fin N) : (finRotate N).symm c = ⟨a.val, by omega⟩ ↔ c = ⟨a.val + 1, by omega⟩ := by
    rw [Equiv.symm_apply_eq, hrot2, eq_comm]
  simp only [hhc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.castLE_mk]
  exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _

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
  rw [eval_columnMinor, eval_columnMinor, ← det_transpose]; congr 1; ext a b
  have hκj : κ.colLen j ≤ N := (κ.colLen_anti 0 j (Nat.zero_le j)).trans hκ
  have h1 : (Fin.castLE hNn (ssytFilling (BoundedSSYT.highestWeight κ hκ) b.val j
      (YoungDiagram.mem_iff_lt_colLen.mpr b.isLt))) = Fin.castLE (hκj.trans hNn) b := by
    ext; exact val_ssytFilling_highestWeight κ hκ _
  have h2 : (ssytFilling (BoundedSSYT.highestWeight κ (hκ.trans (Nat.le_succ N))) a.val j
      (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt)) = Fin.castSucc (Fin.castLE hκj a) := by
    ext; exact val_ssytFilling_highestWeight κ (hκ.trans (Nat.le_succ N)) _
  simp only [transpose_apply, submatrix_apply, Matrix.mul_apply, h1, h2, Fin.sum_univ_castSucc,
    blockSucc_castSucc_castSucc, blockSucc_castSucc_last, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

private theorem eval_columnMinor_highestWeight {S : Type*} [CommRing S] {m n : ℕ}
    {μ : YoungDiagram} (hm : μ.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    (M : Matrix (Fin m) (Fin n) S) (j : ℕ) {k : ℕ} (hk : μ.colLen j = k) :
    eval (fun p ↦ M p.fst p.snd)
        (columnMinor S μ hn (ssytFilling (BoundedSSYT.highestWeight μ hm)) j) =
      (M.submatrix (fun a : Fin k ↦ ⟨a.val, by have := μ.colLen_anti 0 j (Nat.zero_le j); omega⟩)
        (fun b : Fin k ↦ ⟨b.val, by have := μ.colLen_anti 0 j (Nat.zero_le j); omega⟩)).det := by
  rw [eval_columnMinor]
  refine (Matrix.det_reindex_self (finCongr hk) _).symm.trans ?_
  congr 1; ext a b
  have ha : ssytFilling (BoundedSSYT.highestWeight μ hm) ((finCongr hk).symm a).val j
      (YoungDiagram.mem_iff_lt_colLen.mpr ((finCongr hk).symm a).isLt) =
      ⟨a.val, by have := μ.colLen_anti 0 j (Nat.zero_le j); omega⟩ := by
    ext; rw [val_ssytFilling_highestWeight]; simp
  simp only [reindex_apply, submatrix_apply, ha]; rfl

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
  let g := y.submatrix Fin.castSucc (Fin.castLE hNn)
  rw [bideterminant_eq_prod_range S (γ.dropRows 1) _ _ (hK := le_rfl),
    bideterminant_eq_prod_range S γ _ _ (hK := le_rfl), map_prod, map_prod]
  have hrow : (γ.dropRows 1).rowLen 0 ≤ γ.rowLen 0 := by
    rw [YoungDiagram.rowLen_dropRows]; exact γ.rowLen_anti 0 1 (Nat.zero_le 1)
  have hpad : ∏ j ∈ Finset.range ((γ.dropRows 1).rowLen 0),
      eval (fun p ↦ ((Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ * (gᵀ * x)) p.fst p.snd)
        (columnMinor S (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
          (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
            (YoungDiagram.colLen_dropRows_le (n := N) (by omega)))) j) =
      ∏ j ∈ Finset.range (γ.rowLen 0),
        eval (fun p ↦ ((Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ * (gᵀ * x)) p.fst p.snd)
          (columnMinor S (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
            (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
              (YoungDiagram.colLen_dropRows_le (n := N) (by omega)))) j) := by
    refine Finset.prod_subset (Finset.range_mono hrow) fun j _ hj ↦ ?_
    rw [columnMinor_eq_one_of_rowLen_le S (γ.dropRows 1) _ _
      (le_of_not_gt (Finset.mem_range.not.mp hj)), map_one]
  have hpow : y (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0 =
      ∏ _j ∈ Finset.range (γ.rowLen 0), y (Fin.last N) ⟨0, hn⟩ := by simp
  rw [hpow, hpad, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_pos : 0 < γ.colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
  have hcol : γ.colLen j = (γ.dropRows 1).colLen j + 1 := by
    rw [YoungDiagram.colLen_dropRows]; omega
  have hh' : (γ.dropRows 1).colLen j < N := by have := γ.colLen_anti 0 j (Nat.zero_le j); omega
  rw [eval_columnMinor_highestWeight _ _ _ j hcol, eval_columnMinor_highestWeight _ _ _ j rfl]
  exact (det_submatrix_finRotate_blockSucc_mul hNn hn hh' x y hy).symm

/-- On an `(N + 1) × n` matrix `y` whose last row vanishes beyond column `0`, if `η` represents
`c` times the shifted branching product for `(γ.dropRows 1, κ)` via `gramPoly`, then the
`schurMatrix`-translated vector `(y (Fin.last N) 0 ^ γ.rowLen 0) • (schurMatrix κ₀ g *ᵥ η)` has
Gram polynomial evaluating at `x` to `c * branchKernel x y`. -/
theorem eval_gramPoly_schurMatrix_mulVec_eq_mul_branchKernel {S : Type*} [CommRing S]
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
    eval (fun p ↦ x p.fst p.snd) (gramPoly S N κ₀ hκ₀N
      ((y (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0) •
        (schurMatrix κ₀ (y.submatrix Fin.castSucc (Fin.castLE hNn)) *ᵥ
          (Int.castRingHom S ∘ η)))) =
      (c : S) * branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn) x y := by
  have hmap_η : gramPoly S N κ₀ hκ₀N (Int.castRingHom S ∘ η) =
      (c : S) • (mvPolynomialMulLeft (Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ
          (bideterminant S (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
            (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
              (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) *
        bideterminant S κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ))) := by
    have h1 := congrArg (MvPolynomial.map (Int.castRingHom S)) hη
    rw [map_gramPoly, map_zsmul, map_mul, map_mvPolynomialMulLeft, map_bideterminant,
      map_bideterminant] at h1
    have hperm : ((Equiv.Perm.permMatrix ℤ (finRotate N).symm)ᵀ).map (Int.castRingHom S) =
        (Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ := by
      rw [transpose_map, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.map_toMatrix]
    rw [hperm] at h1
    simpa only [zsmul_eq_mul, smul_eq_C_mul, map_intCast] using h1
  rw [map_smul, gramPoly_schurMatrix_mulVec, hmap_η, smul_eval, map_smul, smul_eval,
    eval_mvPolynomialMulLeft, map_mul, eval_mvPolynomialMulLeft, branchKernel_def,
    eval_mvPolynomialMulLeft, branchVector_def, map_mul, eval_mvPolynomialMulLeft, mul_left_comm]
  congr 1
  rw [← mul_assoc, pow_mul_eval_bideterminant_dropRows_highestWeight hNn hn hγ x y hy,
    eval_bideterminant_highestWeight_transpose_mul hNn hκ x y]

end KernelEvaluation

section IntegralBranching

/-- Extracting a monomial coefficient from `eval (Xm.map Int.cast) (gramPoly S N κ₀ hκ₀N θ)`. -/
private theorem coeff_eval_gramPoly_intCast_eq {N n : ℕ} {κ₀ : YoungDiagram}
    (hκ₀N : κ₀.colLen 0 ≤ N) (θ : BoundedSSYT N κ₀ → MvPolynomial (Fin (N + 1) × Fin n) ℤ)
    (x : Fin N × Fin N → ℤ) (m : Fin (N + 1) × Fin n →₀ ℕ) :
    (eval (fun p ↦ ((Matrix.of (Function.curry x)).map
        (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ))) p.fst p.snd)
      (gramPoly (MvPolynomial (Fin (N + 1) × Fin n) ℤ) N κ₀ hκ₀N θ)).coeff m =
      eval x (gramPoly ℤ N κ₀ hκ₀N fun i ↦ (θ i).coeff m) := by
  have hG : gramMatrix (MvPolynomial (Fin (N + 1) × Fin n) ℤ) N κ₀ =
      (gramMatrix ℤ N κ₀).map (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ)) := by
    rw [gramMatrix_map]
  have hB (U : BoundedSSYT N κ₀) :
      bideterminant (MvPolynomial (Fin (N + 1) × Fin n) ℤ) κ₀ hκ₀N (ssytFilling U) =
      MvPolynomial.map (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ))
        (bideterminant ℤ κ₀ hκ₀N (ssytFilling U)) :=
    (map_bideterminant ℤ (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ)) κ₀ hκ₀N _).symm
  have hC : Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ) = C := RingHom.ext_int _ _
  have hevB (U : BoundedSSYT N κ₀) :
      eval (fun p ↦ ((Matrix.of (Function.curry x)).map
          (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ))) p.fst p.snd)
        (bideterminant (MvPolynomial (Fin (N + 1) × Fin n) ℤ) κ₀ hκ₀N (ssytFilling U)) =
      C (eval x (bideterminant ℤ κ₀ hκ₀N (ssytFilling U))) := by
    rw [hB U, eval_map]
    have hhom := (MvPolynomial.hom_eval₂ (bideterminant ℤ κ₀ hκ₀N (ssytFilling U))
      (RingHom.id ℤ) (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ)) x).symm
    have hcomp : (fun p : Fin N × Fin N ↦
        ((Matrix.of (Function.curry x)).map
          (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ))) p.fst p.snd) =
        fun p ↦ (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ)) (x p) := by ext p; simp
    rw [hcomp]
    rw [RingHom.comp_id, hC] at hhom
    exact hhom
  have hG_C (a b : BoundedSSYT N κ₀) :
      gramMatrix (MvPolynomial (Fin (N + 1) × Fin n) ℤ) N κ₀ a b = C (gramMatrix ℤ N κ₀ a b) := by
    rw [hG, Matrix.map_apply]; exact congrFun (congrArg DFunLike.coe hC) _
  simp only [gramPoly_apply, map_sum, smul_eval, hevB, mulVec, dotProduct, hG_C, Finset.sum_mul]
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, mul_comm (θ i), ← mul_assoc, ← map_mul, coeff_C_mul]
  ring

/-- Extracting the shifted monomial coefficient of `c * branchKernel` on the cleared variable
matrix recovers `eval x (fPoly.coeff δ)`. -/
private theorem coeff_branchKernel_clearLastRow_eq {N n : ℕ} (hNn : N ≤ n) (hn : 0 < n)
    {γ κ ν : YoungDiagram} (hν : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i)
    (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N) (c : ℤ) (x : Fin N × Fin N → ℤ)
    (δ : Fin (N + 1) × Fin n →₀ ℕ) :
    ((c : MvPolynomial (Fin (N + 1) × Fin n) ℤ) *
      branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)
        ((Matrix.of (Function.curry x)).map
          (Int.castRingHom (MvPolynomial (Fin (N + 1) × Fin n) ℤ)))
        (Matrix.of fun i j ↦ if j = ⟨0, hn⟩ then X (i, j)
          else X (Fin.last N, ⟨0, hn⟩) * X (i, j) - X (Fin.last N, j) * X (i, ⟨0, hn⟩))).coeff
      (Finsupp.single (Fin.last N, ⟨0, hn⟩)
          (∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ν.rowLen j) + δ) =
      eval x ((c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
        (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
          (hγ.trans hNn) (hκ.trans hNn))).coeff δ) := by
  set S := MvPolynomial (Fin (N + 1) × Fin n) ℤ
  let Xm : Matrix (Fin N) (Fin N) ℤ := Matrix.of (Function.curry x)
  have hdeg : (fun s : Fin n ↦ γ.rowLen s + κ.rowLen s) = fun s : Fin n ↦ ν.rowLen s :=
    funext fun s ↦ (hν s).symm
  have hclear := aeval_clearLastRow_of_mem_dualWeylModule hn (R := ℤ) (S := S)
    (f := mvPolynomialMulLeft (blockSucc Xmᵀ)
      (branchVector ℤ (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)))
    (mvPolynomialMulLeft_mem_dualWeylModule _
      (hdeg ▸ branchVector_mem_dualWeylModule (R := ℤ) (hγ.trans (Nat.le_succ N)) hκ
        (hγ.trans hNn) (hκ.trans hNn))) X
  have halg : algebraMap ℤ S = Int.castRingHom S := RingHom.ext_int _ _
  simp only [aeval_def, halg, ← eval_map, map_mvPolynomialMulLeft, map_branchVector,
    map_blockSucc, transpose_map] at hclear
  have hbk : branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)
        (Xm.map (Int.castRingHom S)) (Matrix.of fun i j ↦ if j = ⟨0, hn⟩ then X (i, j)
          else X (Fin.last N, ⟨0, hn⟩) * X (i, j) - X (Fin.last N, j) * X (i, ⟨0, hn⟩)) =
      (monomial (Finsupp.single (Fin.last N, ⟨0, hn⟩)
        (∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ν.rowLen j)) 1 : S) *
        branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)
          (Xm.map (Int.castRingHom S)) (mvPolynomialX (Fin (N + 1)) (Fin n) ℤ) := by
    rw [← X_pow_eq_monomial]; simpa [branchKernel_def, mvPolynomialX_apply] using hclear
  rw [hbk, mul_left_comm, coeff_monomial_mul, one_mul]
  have hXmap : ((mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ).map (eval x) = Xmᵀ := by
    ext i j; simp [Xm, mvPolynomialX_apply]
  have hevX : eval (fun p ↦ (mvPolynomialX (Fin (N + 1)) (Fin n) ℤ) p.fst p.snd)
      (mvPolynomialMulLeft (blockSucc (Xm.map (Int.castRingHom S))ᵀ)
        (branchVector S (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn))) =
      mvPolynomialMulLeft (blockSucc Xmᵀ)
        (branchVector ℤ (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn)) := by
    rw [← map_branchVector (Int.castRingHom S), ← transpose_map, ← map_blockSucc,
      ← map_mvPolynomialMulLeft, eval_map, RingHom.ext_int (Int.castRingHom S) C]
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
    rw [map_zsmul, map_mvPolynomialMulLeft, map_branchVector, map_blockSucc, hXmap, zsmul_eq_mul,
      branchKernel_def, hevX]
  rw [← hf_ev, coeff_map]

/-- **Construction of the integral branching matrix (polynomial identity).** Under the hypotheses
of `eval_gramPoly_schurMatrix_mulVec_eq_mul_branchKernel`, there exists an integral matrix
`B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ` whose columns satisfy
`∑ U, gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) • b_U =
  c • mvPolynomialMulLeft (blockSucc Xᵀ) branchVector`. -/
theorem exists_int_branchingMatrix_poly {N n : ℕ} (hNn : N ≤ n) (hn : 0 < n)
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
  set S := MvPolynomial (Fin (N + 1) × Fin n) ℤ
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
      ∑ U : BoundedSSYT (N + 1) ν, coords U • bideterminant R ν hνn (ssytFilling U) = fPoly := by
    have hval := congrArg Subtype.val ((standardBasis R (N + 1) hνn).sum_repr ⟨fPoly, hfPoly_mem⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, coe_standardBasis] at hval
    exact hval
  let yClear : Matrix (Fin (N + 1)) (Fin n) S := Matrix.of fun i j ↦
    if j = ⟨0, hn⟩ then X (i, j)
    else X (Fin.last N, ⟨0, hn⟩) * X (i, j) - X (Fin.last N, j) * X (i, ⟨0, hn⟩)
  have hyClear : ∀ j : Fin n, 0 < (j : ℕ) → yClear (Fin.last N) j = 0 := fun j hj ↦ by
    simp [yClear, Fin.ext_iff, hj.ne', mul_comm]
  let θ : BoundedSSYT N κ₀ → S := (yClear (Fin.last N) ⟨0, hn⟩ ^ γ.rowLen 0) •
    (schurMatrix κ₀ (yClear.submatrix Fin.castSucc (Fin.castLE hNn)) *ᵥ (Int.castRingHom S ∘ η))
  let μ : Fin (N + 1) × Fin n →₀ ℕ :=
    Finsupp.single (Fin.last N, ⟨0, hn⟩) (∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ν.rowLen j)
  have hcoeff_mem (δ : Fin (N + 1) × Fin n →₀ ℕ) :
      fPoly.coeff δ ∈ (gramPoly ℤ N κ₀ hκ₀N).range.toAddSubgroup := by
    refine ⟨fun i ↦ (θ i).coeff (μ + δ), MvPolynomial.funext fun x ↦ ?_⟩
    rw [← coeff_eval_gramPoly_intCast_eq hκ₀N θ x (μ + δ),
      eval_gramPoly_schurMatrix_mulVec_eq_mul_branchKernel hNn hn hγ hκ hκ₀N hη
        ((Matrix.of (Function.curry x)).map (Int.castRingHom S)) yClear hyClear,
      coeff_branchKernel_clearLastRow_eq hNn hn hν hγ hκ c x δ]
  have hcoords_mem : ∀ U, ∃ b : BoundedSSYT N κ₀ → ℤ, gramPoly ℤ N κ₀ hκ₀N b = coords U := fun U ↦
    AddSubgroup.mem_of_forall_coeff_sum_smul_bideterminant_mem
      (gramPoly ℤ N κ₀ hκ₀N).range.toAddSubgroup hνn
      (fun δ ↦ hcoords_sum.symm ▸ hcoeff_mem δ) U
  choose Bcol hBcol using hcoords_mem
  refine ⟨(Matrix.of Bcol)ᵀ, ?_⟩
  simpa only [transpose_apply, Matrix.of_apply, hBcol] using hcoords_sum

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
        eval (fun p ↦ y p.fst p.snd) (bideterminant T ν hνn (ssytFilling U)) := by
      rw [← eval_map, map_bideterminant]
    have hgram (U : BoundedSSYT (N + 1) ν) :
        φ (gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U)) =
        ∑ j, (∑ i, gramMatrix T N κ₀ j i * (B i U : T)) *
          eval (fun p ↦ x p.fst p.snd) (bideterminant T κ₀ hκ₀N (ssytFilling j)) := by
      have hcast : (fun i ↦ (B i U : T)) = Int.castRingHom T ∘ (fun i ↦ B i U) := rfl
      have h1 : φ (gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U)) =
          eval (fun p ↦ x p.fst p.snd) (gramPoly T N κ₀ hκ₀N (fun i ↦ (B i U : T))) := by
        rw [hcast, ← map_gramPoly (Int.castRingHom T), eval_map]; rfl
      rw [h1, gramPoly_apply, map_sum]
      simp [smul_eval, mulVec, dotProduct]
    simp only [eval₂_sum, smul_eq_C_mul, eval₂_mul, eval₂_C, hbid, hgram]
    simp only [gramPoly_apply, map_sum, smul_eval, mulVec, dotProduct, evalVector_apply,
      Matrix.map_apply, Int.coe_castRingHom, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun U _ ↦ by ring
  have hR : eval₂ φ (fun p ↦ y p.fst p.snd)
      (c • mvPolynomialMulLeft (blockSucc (mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ)
        (branchVector (MvPolynomial (Fin N × Fin N) ℤ) (hγ.trans (Nat.le_succ N)) hκ
          (hγ.trans hNn) (hκ.trans hNn))) =
      (c : T) * branchKernel (hγ.trans (Nat.le_succ N)) hκ (hγ.trans hNn) (hκ.trans hNn) x y := by
    rw [← eval_map, map_zsmul, map_mvPolynomialMulLeft, map_branchVector, map_blockSucc]
    have hX : ((mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ).map φ = xᵀ := by
      ext i j; simp [φ, mvPolynomialX_apply]
    rw [hX, zsmul_eq_mul, map_mul, map_intCast, branchKernel_def]
  rw [hL, hR] at hev
  exact hev

/-- From the polynomial branching identity, the top covector
`(gramMatrix T N κ₀ *ᵥ evalVector κ₀ hκ₀N 1) ᵥ* B.map (Int.castRingHom T)` expands to
`c • branchVector T` over every commutative ring `T`. -/
theorem sum_vecMul_gramMatrix_mulVec_evalVector_one_of_poly {T : Type*} [CommRing T] {N n : ℕ}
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
  rw [map_sum, map_zsmul, map_mvPolynomialMulLeft, map_branchVector, map_blockSucc] at h1
  have hX : ((mvPolynomialX (Fin N) (Fin N) ℤ)ᵀ).map φ = (1 : Matrix (Fin N) (Fin N) T) := by
    ext i j; simp [φ, mvPolynomialX_apply, Matrix.one_apply, eq_comm]
  rw [hX, blockSucc_one, mvPolynomialMulLeft_one, AlgHom.id_apply, zsmul_eq_mul] at h1
  have hL : ∑ U : BoundedSSYT (N + 1) ν,
      (MvPolynomial.map φ) (gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U) •
        bideterminant (MvPolynomial (Fin N × Fin N) ℤ) ν hνn (ssytFilling U)) =
      ∑ U, ((gramMatrix T N κ₀ *ᵥ evalVector κ₀ hκ₀N (1 : Matrix (Fin N) (Fin N) T)) ᵥ*
          B.map (Int.castRingHom T)) U • bideterminant T ν hνn (ssytFilling U) := by
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [smul_eq_C_mul, map_mul, map_C, map_bideterminant, ← smul_eq_C_mul]
    congr 1
    have hcast : (fun i ↦ (B i U : T)) = Int.castRingHom T ∘ (fun i ↦ B i U) := rfl
    have hgram : φ (gramPoly ℤ N κ₀ hκ₀N (fun i ↦ B i U)) =
        eval (fun p ↦ (1 : Matrix (Fin N) (Fin N) T) p.fst p.snd)
          (gramPoly T N κ₀ hκ₀N (fun i ↦ (B i U : T))) := by
      rw [hcast, ← map_gramPoly (Int.castRingHom T), eval_map]; rfl
    rw [hgram, gramPoly_apply, map_sum]
    simp only [smul_eval, mulVec, dotProduct, vecMul, evalVector_apply, Matrix.map_apply,
      Int.coe_castRingHom, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : gramMatrix T N κ₀ j i = gramMatrix T N κ₀ i j :=
      congrFun (congrFun (transpose_gramMatrix (R := T) (N := N) (μ := κ₀)) i) j
    rw [hsymm]; ring
  rw [hL] at h1
  simpa only [smul_eq_C_mul, map_intCast] using h1

private theorem map_mul_schurMatrix_diagonal_snoc_blockSucc {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {N : ℕ} {κ₀ ν : YoungDiagram}
    (B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ)
    (G : Matrix (Fin N) (Fin N) R) (s : R) :
    (B.map (Int.castRingHom R) * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc G)).map φ =
      B.map (Int.castRingHom S) *
        schurMatrix ν (diagonal (Fin.snoc 1 (φ s)) * blockSucc (G.map φ)) := by
  have hdiag : (diagonal (Fin.snoc (1 : Fin N → R) s)).map φ = diagonal (Fin.snoc 1 (φ s)) := by
    ext a b; by_cases hab : a = b
    · subst hab; refine Fin.lastCases ?_ (fun k ↦ ?_) a <;> simp
    · simp [Matrix.diagonal, hab]
  have hB' : (B.map (Int.castRingHom R)).map φ = B.map (Int.castRingHom S) := by ext a b; simp
  rw [Matrix.map_mul, hB', ← schurMatrix_map, Matrix.map_mul, hdiag, map_blockSucc]

private theorem map_smul_schurMatrix_mul {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {N : ℕ} {κ₀ ν : YoungDiagram} (k : ℕ)
    (B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ)
    (G : Matrix (Fin N) (Fin N) R) (s : R) :
    (s ^ k • (schurMatrix κ₀ G * B.map (Int.castRingHom R))).map φ =
      (φ s) ^ k • (schurMatrix κ₀ (G.map φ) * B.map (Int.castRingHom S)) := by
  have hB' : (B.map (Int.castRingHom R)).map φ = B.map (Int.castRingHom S) := by ext a b; simp
  have hmul : (schurMatrix κ₀ G * B.map (Int.castRingHom R)).map φ =
      schurMatrix κ₀ (G.map φ) * B.map (Int.castRingHom S) := by
    rw [Matrix.map_mul, ← schurMatrix_map, hB']
  ext a b; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
  exact congrArg ((φ s) ^ k * ·) (congrFun (congrFun hmul a) b)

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
    let K := FractionRing P
    let ι : P →+* K := algebraMap P K
    have : Infinite P := Infinite.of_injective C (C_injective _ _)
    have : Infinite K := Infinite.of_injective ι (IsFractionRing.injective P K)
    have : CharZero K :=
      ⟨fun a b h ↦ Nat.cast_injective (IsFractionRing.injective P K (by simpa [ι] using h))⟩
    have hK : (B.map (Int.castRingHom K) *
        schurMatrix ν (diagonal (Fin.snoc 1 (ι sX)) * blockSucc (G.map ι))).mulVecLin =
        ((ι sX) ^ γ.rowLen 0 •
          (schurMatrix κ₀ (G.map ι) * B.map (Int.castRingHom K))).mulVecLin := by
      refine LinearMap.ext_on_range
        (span_range_algebraMap_evalVector_eq_top (R := P) hνn) fun y ↦ ?_
      refine gramPoly_injective hκ₀N (MvPolynomial.funext fun x ↦ ?_)
      let xm : Matrix (Fin N) (Fin N) K := Matrix.of (Function.curry x)
      have hxm : x = fun p ↦ xm p.fst p.snd := rfl
      rw [hxm]
      simp only [LinearMap.smul_apply, mulVecLin_apply,
        ← evalVector_map ν hνn (algebraMap P (FractionRing P)) y, ← mulVec_mulVec,
        schurMatrix_mulVec_evalVector, map_smul, gramPoly_schurMatrix_mulVec, smul_eval,
        eval_mvPolynomialMulLeft]
      rw [eval_gramPoly_mulVec_evalVector_of_poly hNn hγ hκ hκ₀N hνn hB xm _,
        eval_gramPoly_mulVec_evalVector_of_poly hNn hγ hκ hκ₀N hνn hB _ _,
        branchKernel_mul_blockSucc, mul_left_comm]
    refine Matrix.ext fun i j ↦ IsFractionRing.injective P K ?_
    have hfull : (B.map (Int.castRingHom P) *
        schurMatrix ν (diagonal (Fin.snoc 1 sX) * blockSucc G)).map ι =
        (sX ^ γ.rowLen 0 • (schurMatrix κ₀ G * B.map (Int.castRingHom P))).map ι := by
      classical
      rw [map_mul_schurMatrix_diagonal_snoc_blockSucc ι, map_smul_schurMatrix_mul ι]
      ext a b
      have := congrFun (congrArg (fun f ↦ f (Pi.single b 1)) hK) a
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] using this
    exact congrFun (congrFun hfull i) j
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
   expands to `c • branchVector T`;
2. for every `g : Matrix (Fin N) (Fin N) T` and `s : T`,
   `B.map (Int.castRingHom T) * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc g)` equals
   `s ^ γ.rowLen 0 • (schurMatrix κ₀ g * B.map (Int.castRingHom T))`. -/
theorem exists_int_branchingMatrix.{u} {N n : ℕ} (hNn : N ≤ n) (hn : 0 < n)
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
  obtain ⟨B, hB⟩ := exists_int_branchingMatrix_poly hNn hn hν hγ hκ hκ₀N hνn hη
  exact ⟨B, fun T _ ↦ sum_vecMul_gramMatrix_mulVec_evalVector_one_of_poly hNn hγ hκ hκ₀N hνn hB,
    fun T _ g s ↦ mul_schurMatrix_diagonal_snoc_blockSucc_of_poly hNn hγ hκ hκ₀N hνn hB g s⟩

end IntegralBranching

end TauCeti.DualWeylModule
