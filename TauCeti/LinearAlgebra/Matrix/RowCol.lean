/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Rows and columns of matrices

`Matrix.updateCol_mul_updateCol_apply_self` computes the replaced column of a product of matrices
with the same column replaced, when the new column of the right factor is `1` at that index and
supported on a set of rows together with it. `Matrix.eq_transpose_of_fin_one` writes a matrix with
one column as the transpose of the row matrix of that column.
`Matrix.updateCol_submatrix_eq_submatrix_update` replaces a column of a submatrix of `A` by the
chosen rows of a column of `A`: the result is again a submatrix of `A`.
`Matrix.submatrix_zero_succAbove_of_vecCons` and `Matrix.submatrix_succ_succAbove_of_vecCons`
delete a column of the matrix `(v, A)` obtained by prepending a column `v` to `A`.
`Matrix.mul_of_label_eq_of_label_mul` assembles an intertwining identity row by row when the
left multiplier preserves the row labels.
`Matrix.transpose_submatrix_id_mul` reads the columns of `A * B` at `f` as the images under `A` of
the columns of `B` at `f`.
`Matrix.updateCol_zero_mul_updateRow_zero` computes the product of a matrix with one nonzero
column `u` and a matrix with one nonzero row `v`, at the same index, as `vecMulVec u v`.
For the matrix `R` whose only nonzero row is `v`, in row `i`,
`Matrix.conjTranspose_updateRow_zero_mul_self` and `Matrix.updateRow_zero_mul_conjTranspose_self`
compute the products `Rᴴ R = [star vⱼ * vₖ]` and `R Rᴴ = (∑ⱼ vⱼ * star vⱼ) eᵢᵢ`.

For single columns `uc = replicateCol ι u` and `wc = replicateCol ι w` (`ι` with one element),
`Matrix.conjTranspose_replicateCol_mul_replicateCol` computes the `1 × 1` matrix `ucᴴ wc` as the
scalar `star u ⬝ᵥ w`. For the single column `vc = replicateCol ι v` of a vector `v` and a square
matrix `A`, `Matrix.conjTranspose_replicateCol_mul_mul_replicateCol` computes the `1 × 1` matrix
`vcᴴ A vc` as the scalar `star v ⬝ᵥ A *ᵥ v`, the value at `v` of the sesquilinear form of `A`, and
`Matrix.replicateCol_mul_conjTranspose_replicateCol_mul` the rank-one matrix `vc (vcᴴ A)` as
`vecMulVec v (star v ᵥ* A)`. The matrix `vc` has injective `mulVec` exactly when `v ≠ 0`
(`Matrix.mulVec_replicateCol_injective_iff`), its column range is the line of `v`
(`Matrix.range_mulVecLin_replicateCol`), and `vcᴴ A vc = 0` exactly when `v` is isotropic
(`Matrix.conjTranspose_replicateCol_mul_mul_replicateCol_eq_zero_iff`). Every matrix with one
column has this form (`Matrix.replicateCol_col_default`).
`Matrix.smul_vecMulVec_star_eq_mul_diagonal_mul` writes the rank-one matrix
`c • vecMulVec u (star w)` as the product of the column `u`, the `1 × 1` diagonal matrix of `c` and
the row `wᴴ`. For such products with any number of columns, `Matrix.neg_add_mul_diagonal_mul` writes
the negative of `A + U * diagonal d * V` as `-A + U * diagonal (-d) * V`.
-/

public section

namespace Matrix

/-- Replacing column `i` of `P` by `v` makes the `i`-th diagonal entry of the
congruence of `b` equal to the value of its form at `v`. -/
@[simp]
theorem conjTranspose_mul_mul_updateCol_apply_self {m n R : Type*} [Fintype m]
    [DecidableEq n] [NonUnitalSemiring R] [Star R]
    (P : Matrix m n R) (b : Matrix m m R) (i : n) (v : m → R) :
    ((updateCol P i v)ᴴ * b * updateCol P i v) i i = star v ⬝ᵥ b *ᵥ v := by
  rw [mul_mul_apply, ← updateRow_conjTranspose, updateRow_self,
    ← updateRow_transpose, updateRow_self]

/-- The product of a matrix whose only nonzero column is `u`, in column `i`, with a matrix whose
only nonzero row is `v`, in row `i`, is the rank-one matrix `[uⱼ * vₖ]`. -/
@[simp]
theorem updateCol_zero_mul_updateRow_zero {l m n R : Type*} [Fintype m] [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (i : m) (u : l → R) (v : n → R) :
    (0 : Matrix l m R).updateCol i u * (0 : Matrix m n R).updateRow i v = vecMulVec u v := by
  ext j k
  simp [Matrix.mul_apply, updateCol_apply, updateRow_apply, vecMulVec_apply]

/-- For the matrix `R` whose only nonzero row is `v`, `Rᴴ R` is the matrix `[star vⱼ * vₖ]`. -/
@[simp]
theorem conjTranspose_updateRow_zero_mul_self {m n R : Type*} [Fintype m] [DecidableEq m]
    [NonUnitalNonAssocSemiring R] [StarAddMonoid R] (i : m) (v : n → R) :
    (updateRow (0 : Matrix m n R) i v)ᴴ * updateRow (0 : Matrix m n R) i v =
      vecMulVec (star v) v := by
  rw [← updateCol_conjTranspose, conjTranspose_zero, updateCol_zero_mul_updateRow_zero]

/-- For the matrix `R` whose only nonzero row is `v`, in row `i`, the only nonzero entry of `R Rᴴ`
is `∑ⱼ vⱼ * star vⱼ`, at `(i, i)`. -/
@[simp]
theorem updateRow_zero_mul_conjTranspose_self {m n R : Type*} [DecidableEq m] [Fintype n]
    [NonUnitalNonAssocSemiring R] [StarAddMonoid R] (i : m) (v : n → R) :
    updateRow (0 : Matrix m n R) i v * (updateRow (0 : Matrix m n R) i v)ᴴ =
      single i i (∑ j, v j * star (v j)) := by
  rw [← updateCol_conjTranspose, conjTranspose_zero, updateRow_zero_mul_updateCol_zero]
  simp only [dotProduct, Pi.star_apply]

/-- The column `a` of a product of matrices with replaced columns `a`, when the new column `y` of
the right factor is `1` at `a` and supported on `S ∪ {a}`. -/
theorem updateCol_mul_updateCol_apply_self {l p T : Type*} [NonAssocSemiring T] [Fintype p]
    [DecidableEq p] {J : Matrix l p T} {H : Matrix p p T} (a : p) (x : l → T) (y : p → T)
    (S : Finset p) (haS : a ∉ S) (hya : y a = 1) (hy : ∀ k, k ∉ S → k ≠ a → y k = 0) (i : l) :
    (J.updateCol a x * H.updateCol a y) i a = x i + ∑ k ∈ S, J i k * y k := by
  simp only [Matrix.mul_apply, updateCol_self, updateCol_apply]
  have hterm (k : p) : (if k = a then x i else J i k) * y k =
      (if k = a then x i else 0) + if k ∈ S then J i k * y k else 0 := by
    by_cases hka : k = a
    · subst hka
      simp [hya, haS]
    · by_cases hk : k ∈ S
      · simp [hka, hk]
      · simp [hka, hk, hy k hk hka]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp

/-- Replacing the column `a` of a submatrix of `A` by the chosen rows of the column `j` of `A` gives
the submatrix that selects the column `j` at `a`. -/
theorem updateCol_submatrix_eq_submatrix_update {l m n o α : Type*} [DecidableEq o]
    (A : Matrix m n α) (r : l → m) (c : o → n) (a : o) (j : n) :
    (A.submatrix r c).updateCol a (fun b ↦ A (r b) j) = A.submatrix r (Function.update c a j) := by
  ext b k
  by_cases hk : k = a <;> simp [hk]

/-- A matrix with one column is the transpose of the row matrix of its column `0`. -/
theorem eq_transpose_of_fin_one {m R : Type*} (A : Matrix m (Fin 1) R) :
    A = (of ![fun r => A r 0])ᵀ := by
  ext r c
  fin_cases c
  rfl

/-- Deleting the first column of the matrix `(v, A)`, with first column `v` followed by the
columns of `A`, gives back `A`. -/
theorem submatrix_zero_succAbove_of_vecCons {m R : Type*} (v : m → R) {p : ℕ}
    (A : Matrix m (Fin p) R) :
    (of fun r ↦ vecCons (v r) (A r)).submatrix id (0 : Fin (p + 1)).succAbove = A := by
  ext r c
  simp

/-- Deleting the column `i + 1` of the matrix `(v, A)` gives `(v, A')`, where `A'` is `A` with its
column `i` deleted. -/
theorem submatrix_succ_succAbove_of_vecCons {m R : Type*} (v : m → R) {p : ℕ}
    (A : Matrix m (Fin (p + 1)) R) (i : Fin (p + 1)) :
    (of fun r ↦ vecCons (v r) (A r)).submatrix id i.succ.succAbove =
      of fun r ↦ vecCons (v r) (A.submatrix id i.succAbove r) := by
  ext r c
  cases c using Fin.cases <;> simp

/-- Row selection preserves a matrix intertwining identity if the left multiplier has no
entries between distinct row labels and zero absorbs multiplication on the left. The right
multiplier can be rectangular and need not preserve labels. -/
theorem mul_of_label_eq_of_label_mul {R m n p ι : Type*} [AddCommMonoid R] [Mul R]
    [Fintype m] [Fintype p] (L : Matrix m m R) (Q : Matrix p n R)
    (label : m → ι) (A : ι → Matrix m n R) (B : ι → Matrix m p R)
    (hzero : ∀ a : R, 0 * a = 0)
    (hL : ∀ i j, label i ≠ label j → L i j = 0) (h : ∀ t, L * A t = B t * Q) :
    L * of (fun i j ↦ A (label i) i j) = of (fun i j ↦ B (label i) i j) * Q := by
  refine Matrix.ext fun i j ↦ ?_
  calc
    (L * of (fun i j ↦ A (label i) i j)) i j = (L * A (label i)) i j := by
      simp only [Matrix.mul_apply, of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : label i = label k
      · rw [hk]
      · simp only [hL i k hk, hzero]
    _ = (B (label i) * Q) i j := by rw [h]
    _ = (of (fun i j ↦ B (label i) i j) * Q) i j := by
      simp only [Matrix.mul_apply, of_apply]

/-- Every column of `replicateCol ι v` is `v`. -/
@[simp]
theorem col_replicateCol {ι m R : Type*} (v : m → R) (j : ι) : (replicateCol ι v).col j = v := by
  ext i
  rw [col_apply, replicateCol_apply]

/-- The negative of a perturbation `A + U * diagonal d * V` of `A` is the perturbation
`-A + U * diagonal (-d) * V` of `-A`. -/
theorem neg_add_mul_diagonal_mul {ι m n R : Type*} [Fintype ι] [DecidableEq ι]
    [NonUnitalNonAssocRing R] (A : Matrix m n R) (U : Matrix m ι R) (d : ι → R) (V : Matrix ι n R) :
    -(A + U * diagonal d * V) = -A + U * diagonal (fun i ↦ -d i) * V := by
  simp only [← diagonal_neg, Matrix.mul_neg, Matrix.neg_mul, neg_add]

section SingleColumn

variable {ι m R : Type*} [Unique ι]

/-- A matrix with one column is the column matrix of its only column. -/
@[simp]
theorem replicateCol_col_default (X : Matrix m ι R) : replicateCol ι (X.col default) = X := by
  ext i j
  rw [replicateCol_apply, col_apply, Unique.eq_default j]

/-- The column range of a matrix with the single column `v` is the span of `v`. -/
@[simp]
theorem range_mulVecLin_replicateCol [Fintype ι] [CommSemiring R] (v : m → R) :
    LinearMap.range (replicateCol ι v).mulVecLin = Submodule.span R {v} := by
  rw [range_mulVecLin, Set.range_unique, col_replicateCol]

/-- Over a domain, multiplication by a matrix with the single column `v` is injective exactly when
`v` is nonzero. -/
@[simp]
theorem mulVec_replicateCol_injective_iff [Fintype ι] [Semiring R] [IsDomain R] {v : m → R} :
    Function.Injective (replicateCol ι v).mulVec ↔ v ≠ 0 := by
  have h (x : ι → R) (i : m) : (replicateCol ι v *ᵥ x) i = v i * x default := by
    rw [mulVec, dotProduct, Fintype.sum_unique, replicateCol_apply]
  refine ⟨fun hinj hv ↦ ?_, fun hv x y hxy ↦ ?_⟩
  · -- the zero column sends `0` and `1` to the same vector
    subst hv
    refine zero_ne_one (congrFun (hinj (a₁ := 0) (a₂ := 1) (funext fun i ↦ ?_)) default)
    rw [h, h, Pi.zero_apply, zero_mul, zero_mul]
  · -- cancel a nonzero entry of the column
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    funext j
    rw [Unique.eq_default j]
    exact mul_left_cancel₀ hi (by rw [← h, ← h, hxy])

end SingleColumn

/-- The rank-one matrix `c u wᴴ` is the product `U D Wᴴ` for the matrices `U` and `W` with single
columns `u` and `w` and the diagonal matrix `D` with the single entry `c`. The columns may be
indexed by any type with one element. -/
theorem smul_vecMulVec_star_eq_mul_diagonal_mul {m n R : Type*} (ι : Type*) [Fintype ι]
    [DecidableEq ι] [Unique ι] [NonUnitalCommSemiring R] [Star R] (c : R) (u : m → R) (w : n → R) :
    c • vecMulVec u (star w) =
      replicateCol ι u * diagonal (fun _ ↦ c) * (replicateCol ι w)ᴴ := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, mul_assoc, mul_left_comm]

section Form

variable {ι m R : Type*} [Unique ι] [Fintype m] [Semiring R] [StarRing R]

/-- For the columns `uc = replicateCol ι u` and `wc = replicateCol ι w` of vectors `u` and `w`, the
`1 × 1` matrix `ucᴴ wc` is the scalar `star u ⬝ᵥ w`. -/
theorem conjTranspose_replicateCol_mul_replicateCol [DecidableEq ι] (u w : m → R) :
    (replicateCol ι u)ᴴ * replicateCol ι w = (star u ⬝ᵥ w) • (1 : Matrix ι ι R) := by
  rw [conjTranspose_replicateCol, replicateRow_mul_replicateCol]
  ext i i'
  obtain rfl := Subsingleton.elim i i'
  simp

/-- For the column `vc = replicateCol ι v` of a vector `v`, the `1 × 1` matrix `vcᴴ A vc` is the
scalar `star v ⬝ᵥ A *ᵥ v`, the value at `v` of the sesquilinear form of `A`. -/
theorem conjTranspose_replicateCol_mul_mul_replicateCol [DecidableEq ι] (v : m → R)
    (A : Matrix m m R) :
    (replicateCol ι v)ᴴ * A * replicateCol ι v = (star v ⬝ᵥ A *ᵥ v) • (1 : Matrix ι ι R) := by
  rw [Matrix.mul_assoc, ← replicateCol_mulVec, conjTranspose_replicateCol_mul_replicateCol]

/-- For the column `vc = replicateCol ι v` of a vector `v`, the matrix `vcᴴ A vc` vanishes exactly
when `v` is isotropic for the sesquilinear form of `A`, that is `star v ⬝ᵥ A *ᵥ v = 0`. -/
theorem conjTranspose_replicateCol_mul_mul_replicateCol_eq_zero_iff {v : m → R}
    {A : Matrix m m R} :
    (replicateCol ι v)ᴴ * A * replicateCol ι v = 0 ↔ star v ⬝ᵥ A *ᵥ v = 0 := by
  classical
  rw [conjTranspose_replicateCol_mul_mul_replicateCol]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  simpa using congrFun₂ h default default

/-- For the column `vc = replicateCol ι v` of a vector `v`, the rank-one matrix `vc (vcᴴ A)` is
`vecMulVec v (star v ᵥ* A)`. -/
theorem replicateCol_mul_conjTranspose_replicateCol_mul (v : m → R) (A : Matrix m m R) :
    replicateCol ι v * ((replicateCol ι v)ᴴ * A) = vecMulVec v (star v ᵥ* A) := by
  rw [vecMulVec_eq ι, replicateRow_vecMul, conjTranspose_replicateCol]

end Form

section Columns

variable {l m n p R : Type*} [CommSemiring R] [Fintype m]

/-- The columns of a product at `f` are the images under `A` of the columns of `B` at `f`. -/
theorem transpose_submatrix_id_mul (A : Matrix l m R) (B : Matrix m n R) (f : p → n) :
    ((A * B).submatrix id f)ᵀ = A.mulVecLin ∘ (B.submatrix id f)ᵀ := by
  funext b i
  -- The left side is the family of columns of `A * B` at `f`; unfold it to the entry at `(i, f b)`
  -- and the right side to `A` applied to the column of `B` at `f b`.
  change (A * B) i (f b) = (A *ᵥ fun k ↦ B k (f b)) i
  simp only [Matrix.mul_apply, mulVec, dotProduct]

end Columns

end Matrix
