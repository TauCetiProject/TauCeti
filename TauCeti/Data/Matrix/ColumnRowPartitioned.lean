/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Logic.Equiv.Set
import Mathlib.Data.Matrix.Mul
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Partitioned matrices indexed by `Fin (m + n)`

Mathlib's `Matrix.fromRows`, `Matrix.fromCols` and `Matrix.fromBlocks` are indexed by sum types.
Reindexed along `finSumFinEquiv`, they become matrices indexed by `Fin (m + n)`, and their
products with a vector are read off with `Fin.append`, `Fin.castAdd` and `Fin.natAdd` instead of
`Sum.elim`, `Sum.inl` and `Sum.inr`.

## Main results

* `Matrix.mulVec_fromCols_mulVec_of_mul_eq_zero`: after a map killing the first block of
  columns, only the second block contributes to the matrix-vector product.

* `Matrix.mul_fromCols_one_eq_fromCols_one_mul_fromBlocks_iff` characterizes a block
  equation between normalized frames with rectangular second blocks.

* `Matrix.reindex_fromRows_mulVec`: stacking the rows of `A₁` above those of `A₂` stacks the
  products `A₁ v` and `A₂ v`.
* `Matrix.reindex_fromCols_mulVec`: placing the columns of `B₁` before those of `B₂` sends `v` to
  `B₁ v₁ + B₂ v₂`, for the two parts `v₁` and `v₂` of `v`.
* `Matrix.vecMul_of_append`: a row vector `v` times the matrix `[B₁ | B₂]`, whose columns are those
  of `B₁` followed by those of `B₂`, is `v B₁` followed by `v B₂`.
* `Matrix.reindex_fromBlocks_mulVec`: the product of a `2 × 2` block matrix with a vector.
* `Matrix.reindex_fromBlocks_zero_zero_mulVec_append`: a block diagonal matrix acts blockwise on
  a concatenated vector.

`Matrix.snocCol Y v` appends the single column `v` to the columns of `Y`, indexed by `Fin (n + 1)`.

* `Matrix.reindex_fromCols_replicateCol`: it is `Matrix.fromCols` with a matrix of one column.
* `Matrix.mul_snocCol`: left multiplication acts on each column.
* `Matrix.snocCol_submatrix_castSucc`: deleting the last column gives back `Y`.
* `Matrix.snocCol_submatrix_castSucc_succAbove`: deleting an earlier column deletes that column
  of `Y`.

A `3 × 3` block matrix on `(l ⊕ m) ⊕ n` whose off-diagonal parts are given by `Matrix.fromRows`
and `Matrix.fromCols` is regrouped as a block matrix on `l ⊕ (m ⊕ n)` along `Equiv.sumAssoc`.

* `Matrix.fromBlocks_fromBlocks_submatrix_sumAssoc_symm`: the regrouped blocks.

Let a matrix `T` act on the columns `V` and on dual rows `Ψ`, with `Ψ V = 1`, by the same matrix
`W`, and let `U` and `Φ` satisfy `Ψ U = 0` and `Φ V = 0`. Then multiplying `T` by the rows `Ψ`, `Φ`
on the left and by the columns `V`, `U` on the right gives a block diagonal matrix. If the matrix of
these rows and the matrix of these columns are also inverse to each other, which is not assumed, the
product is `T` in the coordinates they give.

* `Matrix.fromRows_mul_mul_fromCols_eq_fromBlocks`: the product is block diagonal, with blocks `W`
  and `Φ T U`.

Taking blocks of rows or columns commutes with `Matrix.map` (`Matrix.toCols₁_map` and its
variants), and partitioning by rows or columns gives equivalences `Matrix.fromRowsEquiv` and
`Matrix.fromColsEquiv`. Reindexing rows along `Equiv.ofInjectiveSumCompl f hf` restricts the first
block of rows along `f` (`Matrix.toRows₁_submatrix_ofInjectiveSumCompl`), and yields
`Matrix.fromRows 1 0` precisely for the inclusion matrix of `f`
(`Matrix.submatrix_ofInjectiveSumCompl_eq_fromRows_one_zero_iff`).

* `Matrix.sum_fromRows`, `Matrix.sum_fromCols`: a sum over partitioned matrices is an iterated sum
  over the two blocks.
-/

public section

namespace Matrix

variable {R : Type*}

/-- When `B` kills the first block of columns, only the second block contributes. -/
theorem mulVec_fromCols_mulVec_of_mul_eq_zero [Semiring R] {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype q] {A : Matrix n m R} {B : Matrix p n R} {C : Matrix n q R}
    (h : B * A = 0) (v : m ⊕ q → R) :
    B *ᵥ (fromCols A C *ᵥ v) = (B * C) *ᵥ (v ∘ Sum.inr) := by
  rw [fromCols_mulVec, mulVec_add, mulVec_mulVec, h, zero_mulVec, zero_add, mulVec_mulVec]

/-- Stacking the rows of `A₁` above those of `A₂`, indexed by `Fin (m₁ + m₂)`, stacks the products
of `A₁` and `A₂` with a vector. -/
theorem reindex_fromRows_mulVec [Semiring R] {m₁ m₂ : ℕ} {n : Type*} [Fintype n]
    (A₁ : Matrix (Fin m₁) n R) (A₂ : Matrix (Fin m₂) n R) (v : n → R) :
    reindex finSumFinEquiv (Equiv.refl n) (fromRows A₁ A₂) *ᵥ v =
      Fin.append (A₁ *ᵥ v) (A₂ *ᵥ v) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.coe_refl,
    Function.comp_id, fromRows_mulVec, Fin.sumElim_comp_finSumFinEquiv_symm]

/-- Placing the columns of `B₁` before those of `B₂`, indexed by `Fin (n₁ + n₂)`, sends `v` to
`B₁ v₁ + B₂ v₂`, where `v₁` and `v₂` are the first `n₁` and the last `n₂` entries of `v`. -/
theorem reindex_fromCols_mulVec [Semiring R] {m : Type*} {n₁ n₂ : ℕ}
    (B₁ : Matrix m (Fin n₁) R) (B₂ : Matrix m (Fin n₂) R) (v : Fin (n₁ + n₂) → R) :
    reindex (Equiv.refl m) finSumFinEquiv (fromCols B₁ B₂) *ᵥ v =
      B₁ *ᵥ (v ∘ Fin.castAdd n₂) + B₂ *ᵥ (v ∘ Fin.natAdd n₁) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_id, fromCols_mulVec]
  simp only [Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- Multiplying a row vector `v` by the matrix `[B₁ | B₂]`, whose columns are those of `B₁` followed
by those of `B₂`, gives `v B₁` followed by `v B₂`. -/
theorem vecMul_of_append [NonUnitalNonAssocSemiring R] {m : Type*} [Fintype m] {n₁ n₂ : ℕ}
    (v : m → R) (B₁ : Matrix m (Fin n₁) R) (B₂ : Matrix m (Fin n₂) R) :
    v ᵥ* (of fun i ↦ Fin.append (B₁ i) (B₂ i)) = Fin.append (v ᵥ* B₁) (v ᵥ* B₂) := by
  ext j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;> simp [vecMul, dotProduct]

/-- The product of the `2 × 2` block matrix with blocks `A`, `B`, `C`, `D`, indexed by
`Fin (m₁ + m₂)` and `Fin (n₁ + n₂)`, with a vector `v` whose first `n₁` and last `n₂` entries are
`v₁` and `v₂` stacks `A v₁ + B v₂` above `C v₁ + D v₂`. -/
theorem reindex_fromBlocks_mulVec [NonUnitalNonAssocSemiring R] {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₁) (Fin n₂) R)
    (C : Matrix (Fin m₂) (Fin n₁) R) (D : Matrix (Fin m₂) (Fin n₂) R) (v : Fin (n₁ + n₂) → R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D) *ᵥ v =
      Fin.append (A *ᵥ (v ∘ Fin.castAdd n₂) + B *ᵥ (v ∘ Fin.natAdd n₁))
        (C *ᵥ (v ∘ Fin.castAdd n₂) + D *ᵥ (v ∘ Fin.natAdd n₁)) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec,
    Fin.sumElim_comp_finSumFinEquiv_symm]
  simp only [Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The block diagonal matrix with blocks `A` and `D`, indexed by `Fin (n₁ + n₂)`, sends the
concatenation of `x` and `y` to the concatenation of `A x` and `D y`. -/
theorem reindex_fromBlocks_zero_zero_mulVec_append [NonUnitalNonAssocSemiring R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (D : Matrix (Fin n₂) (Fin n₂) R) (x : Fin n₁ → R)
    (y : Fin n₂ → R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 D) *ᵥ Fin.append x y =
      Fin.append (A *ᵥ x) (D *ᵥ y) := by
  rw [reindex_fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]

/-- Let `T` act on the columns `V` and on the dual rows `Ψ`, `Ψ V = 1`, by the matrix `W`. If
`Ψ U = 0` and `Φ V = 0`, the product of the rows `Ψ`, `Φ`, the matrix `T` and the columns `V`, `U`
is block diagonal with blocks `W` and `Φ T U`. When the matrix of the rows and the matrix of the
columns are inverse to each other, this product is `T` in the coordinates they give. -/
theorem fromRows_mul_mul_fromCols_eq_fromBlocks [Semiring R] {n l κ κ' : Type*} [Fintype n]
    [Fintype l] [DecidableEq l] {T : Matrix n n R} {V : Matrix n l R} {U : Matrix n κ R}
    {Ψ : Matrix l n R} {Φ : Matrix κ' n R} {W : Matrix l l R} (hΨV : Ψ * V = 1) (hΨU : Ψ * U = 0)
    (hΦV : Φ * V = 0) (hTV : T * V = V * W) (hΨT : Ψ * T = W * Ψ) :
    fromRows Ψ Φ * T * fromCols V U = fromBlocks W 0 0 (Φ * T * U) := by
  have h1 : Ψ * T * U = 0 := by rw [hΨT, Matrix.mul_assoc, hΨU, Matrix.mul_zero]
  have h2 : Φ * T * V = 0 := by
    rw [Matrix.mul_assoc, hTV, ← Matrix.mul_assoc, hΦV, Matrix.zero_mul]
  rw [fromRows_mul, fromRows_mul_fromCols, h1, h2, Matrix.mul_assoc Ψ, hTV, ← Matrix.mul_assoc,
    hΨV, Matrix.one_mul]

/-- Reassociating the row index type `(l ⊕ m) ⊕ n` and the column index type `(l' ⊕ m') ⊕ n'`
of a `3 × 3` block matrix to `l ⊕ (m ⊕ n)` and `l' ⊕ (m' ⊕ n')` regroups its nine blocks. -/
theorem fromBlocks_fromBlocks_submatrix_sumAssoc_symm {l m n l' m' n' : Type*}
    (K : Matrix l l' R) (F₁ : Matrix l m' R) (G₁ : Matrix m l' R) (N : Matrix m m' R)
    (Fₗ : Matrix l n' R) (Fₘ : Matrix m n' R) (Gₗ : Matrix n l' R) (Gₘ : Matrix n m' R)
    (H : Matrix n n' R) :
    (fromBlocks (fromBlocks K F₁ G₁ N) (fromRows Fₗ Fₘ) (fromCols Gₗ Gₘ) H).submatrix
        (Equiv.sumAssoc l m n).symm (Equiv.sumAssoc l' m' n').symm =
      fromBlocks K (fromCols F₁ Fₗ) (fromRows G₁ Gₗ) (fromBlocks N Fₘ Gₘ H) := by
  ext (_ | _ | _) (_ | _ | _) <;> simp

section SnocCol

variable {l m : Type*} {n : ℕ}

/-- The matrix with the columns of `Y` followed by the column `v`. -/
def snocCol (Y : Matrix m (Fin n) R) (v : m → R) : Matrix m (Fin (n + 1)) R :=
  of fun i ↦ Fin.snoc (Y i) (v i)

/-- The first columns of `Matrix.snocCol Y v` are those of `Y`. -/
@[simp] theorem snocCol_apply_castSucc (Y : Matrix m (Fin n) R) (v : m → R) (i : m) (j : Fin n) :
    snocCol Y v i j.castSucc = Y i j := by
  simp [snocCol]

/-- The last column of `Matrix.snocCol Y v` is `v`. -/
@[simp] theorem snocCol_apply_last (Y : Matrix m (Fin n) R) (v : m → R) (i : m) :
    snocCol Y v i (Fin.last n) = v i := by
  simp [snocCol]

/-- Appending a column is placing a matrix with a single column after the others. -/
theorem reindex_fromCols_replicateCol (Y : Matrix m (Fin n) R) (v : m → R) :
    reindex (Equiv.refl m) finSumFinEquiv (fromCols Y (replicateCol (Fin 1) v)) = snocCol Y v := by
  ext i j
  induction j using Fin.lastCases <;> simp

/-- Left multiplication acts on each column of `Matrix.snocCol Y v`. -/
@[simp] theorem mul_snocCol [Fintype m] [NonUnitalNonAssocSemiring R] (A : Matrix l m R)
    (Y : Matrix m (Fin n) R) (v : m → R) : A * snocCol Y v = snocCol (A * Y) (A *ᵥ v) := by
  ext i j
  induction j using Fin.lastCases <;> simp [Matrix.mul_apply, mulVec, dotProduct]

-- `simp` rewrites `(Fin.last n).succAbove` to `Fin.castSucc` by `Fin.succAbove_last`
/-- Deleting the last column of `Matrix.snocCol Y v` gives back `Y`. -/
@[simp]
theorem snocCol_submatrix_castSucc (Y : Matrix m (Fin n) R) (v : m → R) :
    (snocCol Y v).submatrix id Fin.castSucc = Y := by
  ext i j
  simp

/-- Deleting a column of `Matrix.snocCol Y v` other than the last one deletes this column
of `Y`. -/
@[simp]
theorem snocCol_submatrix_castSucc_succAbove (Y : Matrix m (Fin (n + 1)) R) (v : m → R)
    (j : Fin (n + 1)) :
    (snocCol Y v).submatrix id j.castSucc.succAbove =
      snocCol (Y.submatrix id j.succAbove) v := by
  ext i k
  induction k using Fin.lastCases <;> simp

end SnocCol

section Blocks

variable {S m n m₁ m₂ n₁ n₂ : Type*}

/-- The first columns of `A.map f` are the first columns of `A`, mapped by `f`. -/
theorem toCols₁_map (A : Matrix m (n₁ ⊕ n₂) R) (f : R → S) :
    (A.map f).toCols₁ = A.toCols₁.map f := by
  ext; rfl

/-- The last columns of `A.map f` are the last columns of `A`, mapped by `f`. -/
theorem toCols₂_map (A : Matrix m (n₁ ⊕ n₂) R) (f : R → S) :
    (A.map f).toCols₂ = A.toCols₂.map f := by
  ext; rfl

/-- The first rows of `A.map f` are the first rows of `A`, mapped by `f`. -/
theorem toRows₁_map (A : Matrix (m₁ ⊕ m₂) n R) (f : R → S) :
    (A.map f).toRows₁ = A.toRows₁.map f := by
  ext; rfl

/-- The last rows of `A.map f` are the last rows of `A`, mapped by `f`. -/
theorem toRows₂_map (A : Matrix (m₁ ⊕ m₂) n R) (f : R → S) :
    (A.map f).toRows₂ = A.toRows₂.map f := by
  ext; rfl

/-- Concatenating two matrices with the same columns is an equivalence
`Matrix m₁ n R × Matrix m₂ n R ≃ Matrix (m₁ ⊕ m₂) n R`. -/
def fromRowsEquiv : Matrix m₁ n R × Matrix m₂ n R ≃ Matrix (m₁ ⊕ m₂) n R :=
  ((of.symm.prodCongr of.symm).trans (Equiv.sumArrowEquivProdArrow m₁ m₂ (n → R)).symm).trans of

/-- Applying `Matrix.fromRowsEquiv` concatenates the two matrices by rows. -/
@[simp] theorem fromRowsEquiv_apply (A : Matrix m₁ n R × Matrix m₂ n R) :
    fromRowsEquiv A = fromRows A.1 A.2 := by
  ext (i | i) j <;> rfl

/-- The inverse of `Matrix.fromRowsEquiv` extracts the top and bottom row blocks. -/
@[simp] theorem fromRowsEquiv_symm_apply (A : Matrix (m₁ ⊕ m₂) n R) :
    fromRowsEquiv.symm A = (A.toRows₁, A.toRows₂) := by
  rfl

/-- Concatenating two matrices with the same rows is an equivalence
`Matrix m n₁ R × Matrix m n₂ R ≃ Matrix m (n₁ ⊕ n₂) R`. -/
def fromColsEquiv : Matrix m n₁ R × Matrix m n₂ R ≃ Matrix m (n₁ ⊕ n₂) R :=
  (((of.symm.prodCongr of.symm).trans
    (Equiv.arrowProdEquivProdArrow m (fun _ ↦ n₁ → R) (fun _ ↦ n₂ → R)).symm).trans
    (Equiv.piCongrRight fun _ ↦ (Equiv.sumArrowEquivProdArrow n₁ n₂ R).symm)).trans of

/-- Applying `Matrix.fromColsEquiv` concatenates the two matrices by columns. -/
@[simp] theorem fromColsEquiv_apply (A : Matrix m n₁ R × Matrix m n₂ R) :
    fromColsEquiv A = fromCols A.1 A.2 := by
  ext i (j | j) <;> rfl

/-- The inverse of `Matrix.fromColsEquiv` extracts the left and right column blocks. -/
@[simp] theorem fromColsEquiv_symm_apply (A : Matrix m (n₁ ⊕ n₂) R) :
    fromColsEquiv.symm A = (A.toCols₁, A.toCols₂) := by
  rfl

/-- A sum over all matrices with rows indexed by `m₁ ⊕ m₂` is an iterated sum over the top and
bottom row blocks. -/
theorem sum_fromRows {M : Type*} [Fintype (Matrix m₁ n R)] [Fintype (Matrix m₂ n R)]
    [Fintype (Matrix (m₁ ⊕ m₂) n R)] [AddCommMonoid M] (F : Matrix (m₁ ⊕ m₂) n R → M) :
    ∑ A : Matrix (m₁ ⊕ m₂) n R, F A =
      ∑ A₁ : Matrix m₁ n R, ∑ A₂ : Matrix m₂ n R, F (fromRows A₁ A₂) := by
  rw [← fromRowsEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [fromRowsEquiv_apply]

/-- A sum over all matrices with columns indexed by `n₁ ⊕ n₂` is an iterated sum over the left
and right column blocks. -/
theorem sum_fromCols {M : Type*} [Fintype (Matrix m n₁ R)] [Fintype (Matrix m n₂ R)]
    [Fintype (Matrix m (n₁ ⊕ n₂) R)] [AddCommMonoid M] (F : Matrix m (n₁ ⊕ n₂) R → M) :
    ∑ A : Matrix m (n₁ ⊕ n₂) R, F A =
      ∑ A₁ : Matrix m n₁ R, ∑ A₂ : Matrix m n₂ R, F (fromCols A₁ A₂) := by
  rw [← fromColsEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [fromColsEquiv_apply]

/-- Extracting the first block of rows after reindexing along `Equiv.ofInjectiveSumCompl f hf`
restricts the rows along `f`. -/
@[simp]
theorem toRows₁_submatrix_ofInjectiveSumCompl {l : Type*} {f : m₁ → m} (hf : Function.Injective f)
    (g : l → n) (X : Matrix m n R) :
    (X.submatrix (Equiv.ofInjectiveSumCompl f hf) g).toRows₁ = X.submatrix f g := by
  ext a b
  simp [toRows₁]

/-- Reindexing the rows of `X` along `Equiv.ofInjectiveSumCompl f hf` produces `fromRows 1 0`
if and only if `X` is the inclusion matrix of `f`. -/
theorem submatrix_ofInjectiveSumCompl_eq_fromRows_one_zero_iff [Zero R] [One R]
    [DecidableEq m] [DecidableEq m₁] {f : m₁ → m} (hf : Function.Injective f)
    (X : Matrix m m₁ R) :
    X.submatrix (Equiv.ofInjectiveSumCompl f hf) id = fromRows 1 0 ↔
      X = of fun a b ↦ if a = f b then 1 else 0 := by
  have hinc : (of (fun a b ↦ if a = f b then (1 : R) else 0)).submatrix
      (Equiv.ofInjectiveSumCompl f hf) id = fromRows 1 0 := by
    ext (a | ⟨a, ha⟩) b
    · simp [Matrix.one_apply, hf.eq_iff]
    · have hne : a ≠ f b := fun h' ↦ ha ⟨b, h'.symm⟩
      simp [hne]
  rw [← hinc, (submatrix_injective (Equiv.ofInjectiveSumCompl f hf).surjective
    Function.surjective_id).eq_iff]

end Blocks

/-- For normalized periods `(1 | τ)` and `(1 | σ)`, the first block determines the
analytic matrix, and the second tests whether the integral blocks are compatible.
Taking the off-diagonal blocks to be `-b` and `-c` gives the convention of Masser and
Zannier, *Abelian varieties isogenous to no Jacobian*, §4, equation (21) and Lemma 4.1. -/
theorem mul_fromCols_one_eq_fromCols_one_mul_fromBlocks_iff
    [Semiring R] {ι ι' κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] (τ : Matrix ι ι' R) (σ : Matrix κ κ' R)
    (A a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R) (d : Matrix κ' ι' R) :
    A * fromCols 1 τ = fromCols 1 σ * fromBlocks a b c d ↔
      A = a + σ * c ∧ A * τ = b + σ * d := by
  simp [mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]

end Matrix
