/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.IsDiag
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.Mul

/-!
# Block matrix identities

The four blocks extracted from a matrix on sum index types are its submatrices along the
corresponding sum injections. These identities connect the block and submatrix APIs.
The lower-left block of a Hermitian matrix on `m ⊕ n` is the conjugate transpose of its upper-right
block.
For a Hermitian form, the Gram matrix of two concatenated column families has the two
individual Gram matrices on the diagonal and the cross pairings off the diagonal.

The determinant of a block-diagonal matrix `Matrix.blockDiagonal' M` whose blocks may have
different index types is the product of the determinants of its blocks. This is the dependent
version of Mathlib's `Matrix.det_blockDiagonal`, and computes the determinant of a coordinatewise
endomorphism of a finite dependent product.

If every column of a square matrix `M` outside the image of an embedding `e` is the corresponding
column of the identity matrix, then `M` is block triangular for the splitting of its index type
into `Set.range e` and its complement, with identity block on the complement, so its determinant
is the determinant of the square submatrix `M.submatrix e e`.

Multiplying a matrix indexed by `n × ι` on both sides by block-diagonal matrices multiplies each
of its blocks on both sides by the corresponding diagonal blocks.
For a matrix `D` that is block diagonal for a partition `b` of the indices, the block of the
commutator `D * M - M * D` at the labels `a` and `c` is the Sylvester operator of the diagonal
blocks `a` and `c` of `D`, applied to the block of `M`.

A scalar multiple of a block triangular matrix is block triangular.

On a single diagonal block `{i | b i = a}` of a ranking `b`, the square block of a product of two
block triangular matrices is the product of their square blocks, the square block of a block
triangular matrix with unit determinant has unit determinant, and the block diagonal matrix
with prescribed diagonal blocks on the fibres of `b` is block triangular with those blocks.
The nonsingular inverse of a block triangular matrix is block triangular for the same ranking,
including when the determinant is a nonunit and the nonsingular inverse is zero.
Mathlib's nonsingular inverse `M⁻¹` preserves zero entries from columns in a subset `s` to rows
outside `s`.
More generally, if the rows of an invertible matrix `P` are labelled by `f` and its columns by
`g`, and `P i j = 0` whenever `f i ≠ g j`, then `P⁻¹ i j = 0` whenever `g i ≠ f j`.

On a set of indices that is down-closed for a ranking `b`, the square block of a product with a
block lower triangular left factor, or a block upper triangular right factor, is the product of
the square blocks. If the leading blocks on the initial segments `{j | b j ≤ b i}` have unit
determinants, so do the leading blocks on the strict initial segments `{j | b j < b i}`.

An invertible block triangular matrix has invertible leading blocks over any commutative ring.
Consequently, multiplying on the left by an invertible block lower triangular matrix and on the
right by an invertible block upper triangular matrix preserves the condition that leading block
minors are units. This reduces the leading-minor test on a Bruhat expression `L * W * U` to the
test on its Weyl representative `W`. The middle matrix need not be invertible, the outer matrices
need not be unitriangular, and blocks may have arbitrary multiplicities. The result holds on any
down-closed set of block indices, including the empty set, before specializing to all initial
segments. In particular, it applies to weight-space blocks of arbitrary dimensions.

A matrix on a finite index type is indecomposable exactly when its transpose is, because reversing
a chain of nonzero entries of one gives a chain of nonzero entries of the other.

The rectangular identity `Matrix.rectangularIdentity m n R` is the `m × n` matrix with ones on the
diagonal `i = j` and zeros elsewhere. It is the leading `m × n` block of any square identity matrix
of size at least `m` and `n`, and its square blocks along matching row and column indices are
identity matrices.

## Main results

* `Matrix.toBlocks₁₁_eq_submatrix`, `Matrix.toBlocks₁₂_eq_submatrix`,
  `Matrix.toBlocks₂₁_eq_submatrix`, and `Matrix.toBlocks₂₂_eq_submatrix`: block extraction
  as submatrix restriction.
* `Matrix.toSquareBlockProp_eq_submatrix`: a square block is the submatrix along the subtype
  inclusion.
* `Matrix.det_toSquareBlock_isLeft_true`: for the two blocks ranked by `Sum.isLeft`, the square
  block at `true` has the determinant of the upper-left block.
* `Matrix.eq_fromBlocks_of_toBlocks₁₂_eq_zero_of_toBlocks₂₁_eq_zero`: a matrix with vanishing
  off-diagonal blocks is block diagonal.
* `Matrix.IsHermitian.toBlocks₂₁_eq` and `Matrix.IsHermitian.fromBlocks_toBlocks`: a Hermitian
  matrix on `m ⊕ n` is `fromBlocks P u uᴴ D` for its blocks `P`, `u`, `D`.
* `Matrix.det_blockDiagonal'`: `(blockDiagonal' M).det = ∏ i, (M i).det`.
* `Matrix.det_map_toSquareBlockProp`: a ring homomorphism commutes with taking the determinant of
  a square block.
* `Matrix.det_toSquareBlockProp_ne_zero_of_map_eq_one`: the square blocks of a matrix that
  specializes to the identity matrix over a nontrivial ring have nonzero determinants.
* `Matrix.det_eq_det_submatrix_of_col_eq_one`: the determinant of a square matrix whose columns
  off the image of an embedding `e` are those of `1` is the determinant of `M.submatrix e e`.
* `Matrix.submatrix_blockDiagonal_mul_mul_blockDiagonal`: the blocks of
  `blockDiagonal d * X * blockDiagonal d'`.
* `Matrix.toBlock_mul_sub_mul_of_blockDiagonal`: a block of the commutator with a block-diagonal
  matrix is the Sylvester operator of the corresponding diagonal blocks.
* `Matrix.BlockTriangular.smul`: `c • M` is block triangular when `M` is.
* `Matrix.BlockTriangular.conjTranspose` and `Matrix.BlockTriangular.conjTranspose_of_toDual`:
  conjugate transposition reverses the ranking of a block triangular matrix.
* `Matrix.forall_blockTriangular_castSucc_lt_iff`: block triangularity for the partitions `{i ≤ k}`,
  `{k < i}` of `Fin (r + 1)`, `k ∉ J`, in terms of vanishing entries.
* `Matrix.BlockTriangular.toSquareBlock_mul`: on a diagonal block, the product of block
  triangular matrices is the product of their blocks.
* `Matrix.BlockTriangular.isUnit_det_toSquareBlock`: the diagonal blocks of a block triangular
  matrix with unit determinant have unit determinant.
* `Matrix.blockTriangular_reindex_blockDiagonal'` and `Matrix.toSquareBlock_reindex_blockDiagonal'`:
  the block diagonal matrix with the blocks `M a` on the fibres of `b` is block triangular with
  diagonal blocks `M a`.
* `Matrix.reindex_blockDiagonal'_toBlock_eq_iff`: a matrix with rows labelled by `b` and columns by
  `c` is the block diagonal matrix of its blocks at equal labels exactly when its entries vanish
  between different labels.
* `Matrix.BlockTriangular.inv`: Mathlib's nonsingular inverse preserves block triangularity.
* `Matrix.inv_apply_eq_zero_of_notMem_of_mem`: Mathlib's nonsingular inverse preserves a zero block
  from columns in a subset `s` to rows outside `s`.
* `Matrix.units_inv_apply_eq_zero_of_apply_eq_zero`: the inverse of an invertible matrix whose
  entries vanish between rows and columns of different labels vanishes between columns and rows of
  different labels.
* `Matrix.toBlocks₂₁_inv_eq_zero` and `Matrix.toBlocks₁₂_inv_eq_zero`: Mathlib's nonsingular
  inverse of a two-block matrix keeps a zero lower-left, resp. upper-right, block.
* `Matrix.BlockTriangular.toSquareBlockProp_mul_of_toDual` and
  `Matrix.BlockTriangular.toSquareBlockProp_mul`: square blocks of products on down-closed sets.
* `Matrix.submatrix_mul_mul_of_isLowerTriangular_of_isUpperTriangular`: rectangular leading
  submatrices of `L * M * U` only involve the corresponding blocks of the factors.
* `Matrix.det_toSquareBlockProp_mul_mul`: the minor of `L * M * U` on a down-closed set is the
  product of the minors of `L`, `M` and `U`.
* `Matrix.isUnit_det_toSquareBlockProp_lt`: unit leading block minors give unit determinants of
  the leading blocks on the strict initial segments.
* `Matrix.BlockTriangular.isUnit_det_toSquareBlockProp`: leading blocks of an invertible
  block upper triangular matrix have unit determinants.
* `Matrix.BlockTriangular.isUnit_det_toSquareBlockProp_of_toDual`: the lower triangular version.
* `Matrix.isUnit_det_toSquareBlockProp_mul_mul_iff`: the unit-minor test on a down-closed set
  is unchanged by invertible triangular outer factors.
* `Matrix.forall_isUnit_det_toSquareBlockProp_le_mul_mul_iff`: preservation of the test on
  every leading block.
* `Matrix.isIndecomposable_transpose`: a matrix is indecomposable exactly when its transpose is.
* `Matrix.rectangularIdentity`: the `m × n` rectangular identity matrix.
* `Matrix.submatrix_one_castLE_eq_rectangularIdentity`: the leading `m × n` block of a square
  identity matrix is the rectangular identity.
* `Matrix.rectangularIdentity_submatrix_eq_one`: the square blocks of the rectangular identity
  along matching row and column indices are identity matrices.
* `Matrix.eq_diagonal_of_blockTriangular`: a matrix that is both block upper and block lower
  triangular for an injective ranking is diagonal.
* `Matrix.det_toSquareBlock_diagonal_mulSingle`: the determinant of a square block of the diagonal
  matrix with a single entry different from `1`.
* `Matrix.det_toSquareBlock_of_forall_eq`: for a constant labelling, the block of the label is the
  whole matrix and the other blocks are empty.
* `Matrix.prod_det_toSquareBlock_diagonal_zpow` and
  `Matrix.prod_det_toSquareBlock_zpow_of_forall_eq`: products of powers of the determinants of the
  square blocks, for a diagonal matrix and for a constant labelling.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 5, Theorem 7.
* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, AMS (2003),
  Part II, Chapter 1.
-/

open OrderDual

namespace Matrix

-- Keep these bridges as explicit rewrite rules so block expressions retain their simp normal form.
/-- The upper-left block is the submatrix along the left sum injections. -/
public theorem toBlocks₁₁_eq_submatrix {m n p q α : Type*} (M : Matrix (m ⊕ n) (p ⊕ q) α) :
    M.toBlocks₁₁ = M.submatrix Sum.inl Sum.inl :=
  (rfl)

section RectangularIdentity

variable (m n : ℕ) (R : Type*) [Zero R] [One R]

/-- The `m × n` rectangular identity matrix, with entry `1` at `(i, j)` when `i` and `j` have the
same value and `0` otherwise. -/
public def rectangularIdentity : Matrix (Fin m) (Fin n) R :=
  of fun i j ↦ if i.val = j.val then 1 else 0

variable {m n R}

-- Not `@[simp]`, like `Matrix.one_apply`: unfolding would hide the named point in statements
-- such as `TauCeti.eval_rectangularLeadingMinorProd_rectangularIdentity`.
public theorem rectangularIdentity_apply (i : Fin m) (j : Fin n) :
    rectangularIdentity m n R i j = if i.val = j.val then 1 else 0 :=
  (rfl)

/-- The leading `m × n` block of a square identity matrix is the rectangular identity. -/
public theorem submatrix_one_castLE_eq_rectangularIdentity {k : ℕ} (hm : m ≤ k) (hn : n ≤ k) :
    (1 : Matrix (Fin k) (Fin k) R).submatrix (Fin.castLE hm) (Fin.castLE hn) =
      rectangularIdentity m n R := by
  ext i j
  simp [rectangularIdentity_apply, Matrix.one_apply, Fin.ext_iff]

/-- The square block of the rectangular identity on rows `f` and columns `g` is the identity
matrix when `f` is injective and `f i`, `g i` have the same value for every `i`. -/
public theorem rectangularIdentity_submatrix_eq_one {ι : Type*} [DecidableEq ι] {f : ι → Fin m}
    {g : ι → Fin n} (hf : Function.Injective f) (hfg : ∀ i, (f i).val = (g i).val) :
    (rectangularIdentity m n R).submatrix f g = 1 := by
  ext i j
  simp only [submatrix_apply, rectangularIdentity_apply, Matrix.one_apply, ← hfg j, Fin.val_inj,
    hf.eq_iff]

end RectangularIdentity

/-- The upper-right block restricts rows along the left injection and columns along the right. -/
public theorem toBlocks₁₂_eq_submatrix {m n p q α : Type*} (M : Matrix (m ⊕ n) (p ⊕ q) α) :
    M.toBlocks₁₂ = M.submatrix Sum.inl Sum.inr :=
  (rfl)

/-- The lower-left block restricts rows along the right injection and columns along the left. -/
public theorem toBlocks₂₁_eq_submatrix {m n p q α : Type*} (M : Matrix (m ⊕ n) (p ⊕ q) α) :
    M.toBlocks₂₁ = M.submatrix Sum.inr Sum.inl :=
  (rfl)

/-- The lower-right block is the submatrix along the right sum injections. -/
public theorem toBlocks₂₂_eq_submatrix {m n p q α : Type*} (M : Matrix (m ⊕ n) (p ⊕ q) α) :
    M.toBlocks₂₂ = M.submatrix Sum.inr Sum.inr :=
  (rfl)

/-- The square block on `{a | p a}` is the submatrix along the subtype inclusion. -/
public theorem toSquareBlockProp_eq_submatrix {m α : Type*} (M : Matrix m m α) (p : m → Prop) :
    M.toBlock p p = M.submatrix (Subtype.val : {a // p a} → m) Subtype.val :=
  (rfl)

/-- For the two blocks of `m ⊕ n` ranked by `Sum.isLeft`, the square block at `true` has the
determinant of the upper-left block. -/
public theorem det_toSquareBlock_isLeft_true {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.toSquareBlock Sum.isLeft true).det = M.toBlocks₁₁.det := by
  rw [← det_submatrix_equiv_self Equiv.sumIsLeft.symm]
  refine congrArg det (ext fun i j ↦ ?_)
  simp [toSquareBlock_def, toBlocks₁₁, Equiv.sumIsLeft]

/-- A matrix with vanishing off-diagonal blocks is the block-diagonal matrix of its diagonal
blocks. -/
public theorem eq_fromBlocks_of_toBlocks₁₂_eq_zero_of_toBlocks₂₁_eq_zero {m n p q α : Type*}
    [Zero α] {X : Matrix (m ⊕ n) (p ⊕ q) α} (h₁₂ : X.toBlocks₁₂ = 0) (h₂₁ : X.toBlocks₂₁ = 0) :
    X = fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
  rw [← h₁₂, ← h₂₁, fromBlocks_toBlocks]

/-- The lower-left block of a Hermitian block matrix is the conjugate transpose of its upper-right
block. -/
public theorem IsHermitian.toBlocks₂₁_eq {m n α : Type*} [Star α]
    {M : Matrix (m ⊕ n) (m ⊕ n) α} (hM : M.IsHermitian) : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, hM.apply]

/-- A Hermitian block matrix is the block matrix of its diagonal blocks, its upper-right block and
the conjugate transpose of that block. -/
public theorem IsHermitian.fromBlocks_toBlocks {m n α : Type*} [Star α]
    {M : Matrix (m ⊕ n) (m ⊕ n) α} (hM : M.IsHermitian) :
    Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ = M := by
  rw [← hM.toBlocks₂₁_eq, Matrix.fromBlocks_toBlocks]

/-- The Gram matrix of concatenated columns for a Hermitian form `G` has the two individual
Gram matrices as diagonal blocks and conjugate-transpose cross blocks. -/
public theorem IsHermitian.conjTranspose_fromCols_mul_mul_fromCols {m n p R : Type*}
    [Fintype m] [Semiring R] [StarRing R] {G : Matrix m m R} (hG : G.IsHermitian)
    (A : Matrix m n R) (B : Matrix m p R) :
    (fromCols A B)ᴴ * G * fromCols A B =
      Matrix.fromBlocks (Aᴴ * G * A) (Aᴴ * G * B) (Aᴴ * G * B)ᴴ (Bᴴ * G * B) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hG.eq, Matrix.mul_assoc]

/-- The determinant of a block-diagonal matrix with blocks of possibly different sizes is the
product of the determinants of the blocks. This is the dependent version of
`Matrix.det_blockDiagonal`. -/
@[simp]
public theorem det_blockDiagonal' {o R : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  -- `BlockTriangular.det_fintype` needs a linear order on the block indices; any one will do.
  let _ : LinearOrder o := Equiv.linearOrder (Fintype.equivFin o)
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← det_reindex_self (Equiv.sigmaSubtype i)]
  congr 1
  ext j k
  -- The `@[simps]` lemmas of `Equiv.sigmaSubtype` only give the first component of
  -- `(Equiv.sigmaSubtype i).symm j`, so the definition is unfolded to see that it is `⟨i, j⟩`.
  simp [toSquareBlock_def, Equiv.sigmaSubtype]

/-- Multiplying on the left by `blockDiagonal d` and on the right by `blockDiagonal d'` sends the
block `X_(i,j)` to `d i * X_(i,j) * d' j`. -/
public theorem submatrix_blockDiagonal_mul_mul_blockDiagonal {n ι R : Type*} [Fintype n]
    [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R] (d d' : ι → Matrix n n R)
    (X : Matrix (n × ι) (n × ι) R) (i j : ι) :
    (blockDiagonal d * X * blockDiagonal d').submatrix (·, i) (·, j) =
      d i * X.submatrix (·, i) (·, j) * d' j := by
  ext a b
  simp [Matrix.mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, Finset.sum_mul, ite_mul,
    mul_ite]

/-- Restricting to a square block commutes with any entrywise map. -/
@[simp]
public theorem map_toSquareBlockProp {m R S : Type*} (M : Matrix m m R) (p : m → Prop)
    (f : R → S) : (M.map f).toBlock p p = (M.toBlock p p).map f :=
  (rfl)

/-- A square block with unit determinant retains that property under a ring homomorphism. -/
public theorem _root_.IsUnit.det_map_toSquareBlockProp {m R S : Type*} [Fintype m]
    [DecidableEq m] [CommRing R] [CommRing S] {M : Matrix m m R} {p : m → Prop}
    [DecidablePred p] (h : IsUnit (M.toBlock p p).det) (f : R →+* S) :
    IsUnit ((M.map f).toBlock p p).det := by
  rw [map_toSquareBlockProp, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact h.map f

/-- The determinant of a square block of the image of a matrix under a ring homomorphism is the
image of the determinant of that square block. -/
public theorem det_map_toSquareBlockProp {m R S : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix m m R) (p : m → Prop) [DecidablePred p] :
    ((M.map f).toBlock p p).det = f (M.toBlock p p).det := by
  rw [map_toSquareBlockProp, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- Every square block of a matrix has nonzero determinant when some ring homomorphism to a
nontrivial ring sends the matrix to the identity matrix. -/
public theorem det_toSquareBlockProp_ne_zero_of_map_eq_one {m R S : Type*} [Fintype m]
    [DecidableEq m] [CommRing R] [CommRing S] [Nontrivial S] {M : Matrix m m R} (f : R →+* S)
    (hM : M.map f = 1) (p : m → Prop) [DecidablePred p] : (M.toBlock p p).det ≠ 0 := by
  intro h
  simpa [h, hM] using det_map_toSquareBlockProp f M p

/-- If the columns of `M` off the image of `e` are those of the identity matrix, then the
determinant of `M` is the determinant of its square submatrix on the rows and columns `e`. -/
public theorem det_eq_det_submatrix_of_col_eq_one {n r R : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [CommRing R] (M : Matrix n n R) (e : r ↪ n)
    (h : ∀ k ∉ Set.range e, ∀ i, M i k = (1 : Matrix n n R) i k) :
    M.det = (M.submatrix e e).det := by
  rw [M.twoBlockTriangular_det' (· ∈ Set.range e) fun i hi j hj ↦ by
    rw [h j hj, one_apply_ne fun hij : i = j ↦ hj (hij ▸ hi)]]
  have hone : M.toBlock (fun i ↦ i ∉ Set.range e) (fun i ↦ i ∉ Set.range e) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      simp [h i hi]
    · simp [h j hj, hij]
  have hblock : M.toBlock (· ∈ Set.range e) (· ∈ Set.range e) = (M.submatrix e e).submatrix
      (Equiv.ofInjective e e.injective).symm (Equiv.ofInjective e e.injective).symm := by
    ext ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    simp
  rw [hone, det_one, mul_one, hblock]
  -- `convert` identifies the two `Fintype` instances on `Set.range e` (subtype and range).
  convert det_submatrix_equiv_self _ (M.submatrix e e)

/-- The conjugate transpose of a block triangular matrix is block triangular for the reversed
ranking. -/
public theorem BlockTriangular.conjTranspose {m R α : Type*} [AddMonoid R] [StarAddMonoid R] [LT α]
    {M : Matrix m m R} {b : m → α} (h : M.BlockTriangular b) : Mᴴ.BlockTriangular (toDual ∘ b) :=
  fun _ _ hij ↦ by rw [conjTranspose_apply, h (toDual_lt_toDual.mp hij), star_zero]

/-- The conjugate transpose of a block lower triangular matrix is block upper triangular. -/
public theorem BlockTriangular.conjTranspose_of_toDual {m R α : Type*} [AddMonoid R]
    [StarAddMonoid R] [LT α] {M : Matrix m m R} {b : m → α}
    (h : M.BlockTriangular (toDual ∘ b)) : Mᴴ.BlockTriangular b :=
  fun _ _ hij ↦ by rw [conjTranspose_apply, h (toDual_lt_toDual.mpr hij), star_zero]

/-- A square matrix of size `r + 1` is block upper triangular for each of the partitions `{i ≤ k}`,
`{k < i}` with `k ∉ J` exactly when its entries `M i j` with `j ≤ k < i` for some `k ∉ J` vanish. -/
public theorem forall_blockTriangular_castSucc_lt_iff {r : ℕ} {R : Type*} [Zero R]
    {J : Set (Fin r)} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R} :
    (∀ k ∉ J, M.BlockTriangular fun i ↦ decide (k.castSucc < i)) ↔
      ∀ (i j : Fin (r + 1)) (k : Fin r), j ≤ k.castSucc → k.succ ≤ i → k ∉ J → M i j = 0 := by
  simp only [BlockTriangular, Bool.lt_iff, decide_eq_false_iff_not, not_lt, decide_eq_true_eq]
  exact ⟨fun h i j k hj hi hk ↦ h k hk ⟨hj, Fin.castSucc_lt_iff_succ_le.mpr hi⟩,
    fun h k hk i j hij ↦ h i j k hij.1 (Fin.castSucc_lt_iff_succ_le.mp hij.2) hk⟩

/-! ### Indecomposability -/

/-- A matrix on a finite index type is indecomposable exactly when its transpose is. -/
@[simp]
public theorem isIndecomposable_transpose {m R : Type*} [Finite m] [Zero R] {M : Matrix m m R} :
    Mᵀ.IsIndecomposable ↔ M.IsIndecomposable := by
  simp_rw [isIndecomposable_iff_reflTransGen, transpose_apply]
  exact ⟨fun h i j ↦ (h j i).swap, fun h i j ↦ (h j i).swap⟩

/-- The transpose of an indecomposable matrix on a finite index type is indecomposable. -/
public protected theorem IsIndecomposable.transpose {m R : Type*} [Finite m] [Zero R]
    {M : Matrix m m R} (hM : M.IsIndecomposable) : Mᵀ.IsIndecomposable :=
  isIndecomposable_transpose.2 hM

/-! ### Diagonal blocks -/

section DiagonalBlocks

variable {m n R α : Type*}

/-- If every summand through an inner index outside `q` vanishes on the selected rows and
columns, the block of the product is the product of the blocks through `q`. -/
public theorem toBlock_mul_of_mul_eq_zero {n p : Type*} [Fintype n] [AddCommMonoid R] [Mul R]
    (A : Matrix m n R) (B : Matrix n p R) (s : m → Prop) (q : n → Prop) (t : p → Prop)
    [Fintype {j // q j}] (h : ∀ i j k, s i → ¬ q j → t k → A i j * B j k = 0) :
    (A * B).toBlock s t = A.toBlock s q * B.toBlock q t := by
  refine Matrix.ext fun i k ↦ ?_
  simp only [toBlock_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun j hj ↦ h i j k i.property (fun hq ↦ hj ⟨⟨j, hq⟩, rfl⟩) k.property)
    (fun _ ↦ rfl)).symm

section BlockProducts

variable {n o κ : Type*} [Fintype n] {p : n → κ}

/-- If `M` is block diagonal for the partition `p`, the block of `M * Λ` with rows labelled `a`
and columns selected by `q` is the diagonal block `a` of `M` times that block of `Λ`. -/
public theorem toBlock_mul_of_forall_ne_apply_eq_zero_left [NonUnitalNonAssocSemiring R]
    [DecidableEq κ] {M : Matrix n n R} {Λ : Matrix n o R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (a : κ) (q : o → Prop) :
    (M * Λ).toBlock (p · = a) q = M.toSquareBlock p a * Λ.toBlock (p · = a) q := by
  refine toBlock_mul_of_mul_eq_zero M Λ _ (p · = a) q fun i j _ hi hj _ ↦ ?_
  rw [hM i j (hi.trans_ne (Ne.symm hj)), zero_mul]

/-- If `M` is block diagonal for the partition `p`, the block of `Λ * M` with rows selected by `q`
and columns labelled `b` is the corresponding block of `Λ` times the diagonal block `b` of `M`. -/
public theorem toBlock_mul_of_forall_ne_apply_eq_zero_right [NonUnitalNonAssocSemiring R]
    [DecidableEq κ] {M : Matrix n n R} {Λ : Matrix o n R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (q : o → Prop) (b : κ) :
    (Λ * M).toBlock q (p · = b) = Λ.toBlock q (p · = b) * M.toSquareBlock p b := by
  refine toBlock_mul_of_mul_eq_zero Λ M q (p · = b) _ fun _ i j _ hi hj ↦ ?_
  rw [hM i j (fun h ↦ hi (h.trans hj)), mul_zero]

end BlockProducts

/-- If `D` is block diagonal for the partition `b`, then on the block of the labels `a` and `c`
the commutator `D * M - M * D` is the Sylvester operator of the diagonal blocks `a` and `c`
of `D`. -/
public theorem toBlock_mul_sub_mul_of_blockDiagonal [Fintype m] [DecidableEq α]
    [NonUnitalNonAssocRing R]
    {b : m → α} {D : Matrix m m R} (hD : ∀ i j, b i ≠ b j → D i j = 0) (M : Matrix m m R)
    (a c : α) :
    (D * M - M * D).toBlock (b · = a) (b · = c) =
      D.toSquareBlock b a * M.toBlock (b · = a) (b · = c) -
        M.toBlock (b · = a) (b · = c) * D.toSquareBlock b c := by
  rw [toBlock_sub, toBlock_mul_of_forall_ne_apply_eq_zero_left hD,
    toBlock_mul_of_forall_ne_apply_eq_zero_right hD]

/-- Multiplication on both sides by matrices supported on the diagonal blocks restricts to
multiplication by their respective diagonal blocks. -/
public theorem toSquareBlock_mul_mul_of_blockDiagonal [Fintype m] [DecidableEq α]
    [NonUnitalNonAssocSemiring R] {b : m → α} (a : α) (D C E : Matrix m m R)
    (hD : ∀ i j, b i ≠ b j → D i j = 0) (hE : ∀ i j, b i ≠ b j → E i j = 0) :
    (D * C * E).toSquareBlock b a =
      D.toSquareBlock b a * C.toSquareBlock b a * E.toSquareBlock b a := by
  let f : {i // b i = a} → m := Subtype.val
  -- The submatrix product lemmas use the fibre inclusion as an explicit index map.
  change (D * C * E).submatrix f f = D.submatrix f f * C.submatrix f f * E.submatrix f f
  rw [submatrix_mul_of_injective_right (D * C) E f f f Subtype.val_injective,
    submatrix_mul_of_injective D C f f f Subtype.val_injective]
  · intro i j hij
    have hj : b j = a := by
      by_contra h
      exact hij (hD i j (fun he ↦ h (he.symm.trans i.property)))
    exact ⟨⟨j, hj⟩, rfl⟩
  · intro j k hjk
    have hj : b j = a := by
      by_contra h
      exact hjk (hE j k (fun he ↦ h (he.trans k.property)))
    exact ⟨⟨j, hj⟩, rfl⟩

/-- On a diagonal block, the product of two block triangular matrices is the product of their
diagonal blocks: a term `A i k * B k j` with `b i = b j = a` vanishes unless `b k = a`. -/
public theorem BlockTriangular.toSquareBlock_mul [Fintype m] [LinearOrder α]
    [NonUnitalNonAssocSemiring R] {b : m → α} {A B : Matrix m m R}
    (hA : A.BlockTriangular b) (hB : B.BlockTriangular b) (a : α) :
    (A * B).toSquareBlock b a = A.toSquareBlock b a * B.toSquareBlock b a := by
  ext i j
  simp only [toSquareBlock_def, toBlock_apply, Matrix.mul_apply]
  refine (Fintype.sum_subtype_add_sum_subtype (fun k => b k = a)
    fun k => A i k * B k j).symm.trans ?_
  rw [Fintype.sum_eq_zero (fun k : {k // ¬b k = a} => A i k * B k j) fun k => ?_, add_zero]
  rcases lt_or_gt_of_ne k.property with hk | hk
  · rw [hA (i.property.symm ▸ hk : b k < b i), zero_mul]
  · rw [hB (j.property.symm ▸ hk : b j < b k), mul_zero]

/-- The nonsingular inverse of a block triangular matrix is block triangular.
When the determinant is a nonunit, the nonsingular inverse is zero. -/
public theorem BlockTriangular.inv [Fintype m] [DecidableEq m] [CommRing R]
    [LinearOrder α] {b : m → α} {M : Matrix m m R} (hM : M.BlockTriangular b) :
    M⁻¹.BlockTriangular b := by
  by_cases hdet : IsUnit M.det
  · let : Invertible M := invertibleOfIsUnitDet M hdet
    exact blockTriangular_inv_of_blockTriangular hM
  · rw [nonsing_inv_apply_not_isUnit _ hdet]
    exact BlockTriangular.zero

/-- The diagonal blocks of a block triangular matrix with unit determinant have unit
determinant. -/
public theorem BlockTriangular.isUnit_det_toSquareBlock [Fintype m] [DecidableEq m] [CommRing R]
    [LinearOrder α] {b : m → α} {A : Matrix m m R} (hA : A.BlockTriangular b)
    (h : IsUnit A.det) (a : α) : IsUnit (A.toSquareBlock b a).det := by
  classical
  by_cases ha : a ∈ Finset.univ.image b
  · rw [hA.det] at h
    exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun a ↦ (A.toSquareBlock b a).det) ha) h
  · have : IsEmpty {i // b i = a} :=
      ⟨fun i ↦ ha (Finset.mem_image.2 ⟨i, Finset.mem_univ _, i.property⟩)⟩
    simp

/-- The determinant of a block triangular matrix is a unit if and only if the determinants
of its diagonal blocks are units. -/
public theorem BlockTriangular.isUnit_det_iff [Fintype m] [DecidableEq m] [CommRing R]
    [LinearOrder α] {b : m → α} {A : Matrix m m R} (hA : A.BlockTriangular b) :
    IsUnit A.det ↔ ∀ a, IsUnit (A.toSquareBlock b a).det := by
  refine ⟨hA.isUnit_det_toSquareBlock, fun h ↦ ?_⟩
  classical
  rw [hA.det]
  exact IsUnit.prod_iff.mpr (fun a _ ↦ h a)

/-- A block triangular matrix is invertible exactly when every diagonal block is invertible. -/
public theorem BlockTriangular.isUnit_iff_forall_isUnit_blockDiag' {ι : Type*} [Fintype ι]
    [LinearOrder ι]
    {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [CommRing R]
    {A : Matrix (Σ i, β i) (Σ i, β i) R} (hA : A.BlockTriangular Sigma.fst) :
    IsUnit A ↔ ∀ i, IsUnit (A.blockDiag' i) := by
  rw [Matrix.isUnit_iff_isUnit_det, hA.isUnit_det_iff]
  refine forall_congr' fun i ↦ ?_
  let e : {p : Σ j, β j // p.fst = i} ≃ β i := Equiv.sigmaSubtype i
  have hsub : (A.toSquareBlock Sigma.fst i).submatrix e.symm e.symm = A.blockDiag' i := by
    ext a₁ a₂
    -- The inverse sigma-fibre equivalence sends each index `a` to `⟨i, a⟩`.
    rfl
  rw [← Matrix.det_submatrix_equiv_self e.symm, hsub, Matrix.isUnit_iff_isUnit_det]

/-- The diagonal blocks of the identity matrix are identity matrices. -/
public theorem toSquareBlock_one [DecidableEq m] [Zero R] [One R] (b : m → α) (a : α) :
    (1 : Matrix m m R).toSquareBlock b a = 1 :=
  toBlock_one_self _

/-- Two matrices with the same diagonal blocks agree at the positions in a diagonal block. -/
public theorem apply_eq_of_toSquareBlock_eq {b : m → α} {A B : Matrix m m R}
    (h : ∀ a, A.toSquareBlock b a = B.toSquareBlock b a) {i j : m} (hij : b i = b j) :
    A i j = B i j := by
  simpa [toSquareBlock_def] using congr_fun₂ (h (b i)) ⟨i, rfl⟩ ⟨j, hij.symm⟩

/-- The block diagonal matrix with the diagonal blocks `M a` on the fibres `{i | b i = a}`, that
is `blockDiagonal' M` reindexed along `Equiv.sigmaFiberEquiv b`, is block triangular for `b`. -/
public theorem blockTriangular_reindex_blockDiagonal' [Preorder α] [DecidableEq α] [Zero R]
    {b : m → α} (M : (a : α) → Matrix {i // b i = a} {i // b i = a} R) :
    (reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv b) (blockDiagonal' M)).BlockTriangular
      b := fun i j hij => by
  rw [reindex_apply, submatrix_apply, blockDiagonal'_apply, dite_eq_right]
  rw [Equiv.sigmaFiberEquiv_symm_apply_fst, Equiv.sigmaFiberEquiv_symm_apply_fst]
  exact hij.ne'

/-- The diagonal blocks of the block diagonal matrix with the blocks `M a` on the fibres of `b` are
the `M a`. -/
public theorem toSquareBlock_reindex_blockDiagonal' [DecidableEq α] [Zero R] {b : m → α}
    (M : (a : α) → Matrix {i // b i = a} {i // b i = a} R) (a : α) :
    (reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv b) (blockDiagonal' M)).toSquareBlock
      b a = M a := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  subst hi
  have h_i : (Equiv.sigmaFiberEquiv b).symm i = ⟨b i, ⟨i, rfl⟩⟩ :=
    Sigma.subtype_ext (Equiv.sigmaFiberEquiv_symm_apply_fst b i)
      (Equiv.sigmaFiberEquiv_symm_apply_snd_coe b i)
  have h_j : (Equiv.sigmaFiberEquiv b).symm j = ⟨b i, ⟨j, hj⟩⟩ :=
    Sigma.subtype_ext ((Equiv.sigmaFiberEquiv_symm_apply_fst b j).trans hj)
      (Equiv.sigmaFiberEquiv_symm_apply_snd_coe b j)
  simp [h_i, h_j]

/-- **A matrix is block diagonal exactly when its entries vanish between different labels.** Here
the rows are labelled by `b` and the columns by `c`, and the diagonal blocks are the submatrices
with rows in a fibre of `b` and columns in the fibre of `c` over the same label. For a square matrix
with `b = c` these are the blocks `M.toSquareBlock b a`. -/
public theorem reindex_blockDiagonal'_toBlock_eq_iff [DecidableEq α] [Zero R] {b : m → α}
    {c : n → α} {M : Matrix m n R} :
    reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv c)
        (blockDiagonal' fun a ↦ M.toBlock (fun i ↦ b i = a) fun j ↦ c j = a) = M ↔
      ∀ i j, b i ≠ c j → M i j = 0 := by
  rw [← Equiv.eq_symm_apply, ← Matrix.ext_iff]
  constructor
  · intro h i j hij
    simpa [blockDiagonal'_apply_ne _ _ _ hij] using (h ⟨b i, i, rfl⟩ ⟨c j, j, rfl⟩).symm
  · rintro h ⟨a, i, hi⟩ ⟨a', j, hj⟩
    obtain rfl | ha := eq_or_ne a a'
    · simp [blockDiagonal'_apply_eq]
    · simp [blockDiagonal'_apply_ne _ _ _ ha, h i j (hi.trans_ne (hj ▸ ha))]

/-- If `M` has zero entries from columns in a subset `s` to rows outside `s`, then Mathlib's
nonsingular inverse `M⁻¹` has the same property. When `M.det` is not a unit, `M⁻¹ = 0` by
definition of Mathlib's nonsingular inverse, so the conclusion holds trivially. -/
public theorem inv_apply_eq_zero_of_notMem_of_mem [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) {s : Set m} (hM : ∀ k l, k ∉ s → l ∈ s → M k l = 0) {i j : m}
    (hi : i ∉ s) (hj : j ∈ s) : M⁻¹ i j = 0 := by
  classical
  by_cases h : IsUnit M.det
  · have := M.invertibleOfIsUnitDet h
    let b (k : m) : Bool := decide (k ∉ s)
    have hb : M.BlockTriangular b := fun k l hlk ↦ by
      simp only [b, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq, not_not] at hlk
      exact hM k l hlk.2 hlk.1
    exact blockTriangular_inv_of_blockTriangular hb (by simp [b, Bool.lt_iff, hi, hj])
  · rw [nonsing_inv_apply_not_isUnit M h, Matrix.zero_apply]

/-- **An invertible matrix respecting labellings has an inverse respecting them.** Label the rows
of `P` by `f` and its columns by `g`. If `P` has vanishing `(i, j)` entry whenever the label `f i`
of the row differs from the label `g j` of the column, then `P⁻¹` has vanishing `(i, j)` entry
whenever `g i ≠ f j`. For an index type `X` of degrees, this says that the inverse of a change of
basis between two homogeneous bases of a graded module is again homogeneous of degree zero.
Unlike `Matrix.inv_apply_eq_zero_of_notMem_of_mem`, rows and columns carry different labellings,
the labels need not be ordered and the entries need not commute. -/
public theorem units_inv_apply_eq_zero_of_apply_eq_zero {X : Type*} [Fintype m] [DecidableEq m]
    [Semiring R] {P : (Matrix m m R)ˣ} {f g : m → X}
    (hP : ∀ i j, f i ≠ g j → (P : Matrix m m R) i j = 0) {i j : m} (hij : g i ≠ f j) :
    (↑P⁻¹ : Matrix m m R) i j = 0 := by
  classical
  -- The diagonal indicator matrices `Ef` and `Eg` of the label `f j` for the two labellings:
  -- the hypothesis says `Ef * P = P * Eg`, so `P⁻¹ * Ef = Eg * P⁻¹`.
  set Ef : Matrix m m R := diagonal fun k ↦ if f k = f j then 1 else 0
  set Eg : Matrix m m R := diagonal fun k ↦ if g k = f j then 1 else 0
  have hfg : Ef * (P : Matrix m m R) = P * Eg := by
    ext a b
    rw [diagonal_mul, mul_diagonal]
    by_cases hab : f a = g b
    · rw [hab]
      split_ifs <;> simp
    · rw [hP a b hab, mul_zero, zero_mul]
  have h := congr_fun₂ (SemiconjBy.units_inv_symm_left (a := P) hfg.symm).eq i j
  rwa [mul_diagonal, diagonal_mul, ite_eq_left rfl, ite_eq_right hij, mul_one, zero_mul] at h

/-- Mathlib's nonsingular inverse of a two-block square matrix with zero lower-left block has zero
lower-left block. No invertibility is assumed: a singular `M` has `M⁻¹ = 0`. -/
public theorem toBlocks₂₁_inv_eq_zero {n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] {M : Matrix (m ⊕ n) (m ⊕ n) R} (hM : M.toBlocks₂₁ = 0) :
    M⁻¹.toBlocks₂₁ = 0 := by
  ext i j
  refine inv_apply_eq_zero_of_notMem_of_mem M (s := Set.range Sum.inl) ?_ (by simp) (by simp)
  rintro (a | a) (b | b) ha hb <;> simp at ha hb
  exact congrFun₂ hM a b

/-- Mathlib's nonsingular inverse of a two-block square matrix with zero upper-right block has zero
upper-right block. No invertibility is assumed: a singular `M` has `M⁻¹ = 0`. -/
public theorem toBlocks₁₂_inv_eq_zero {n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] {M : Matrix (m ⊕ n) (m ⊕ n) R} (hM : M.toBlocks₁₂ = 0) :
    M⁻¹.toBlocks₁₂ = 0 := by
  rw [← transpose_eq_zero, ← toBlocks₂₁_transpose, transpose_nonsing_inv]
  exact toBlocks₂₁_inv_eq_zero (M := Mᵀ) (by rw [toBlocks₂₁_transpose, hM, transpose_zero])

end DiagonalBlocks

/-! ### Leading blocks -/

section LeadingBlocks

variable {m R α : Type*} [Fintype m] [LinearOrder α] {b : m → α}

/-- **Leading blocks of a product with a block lower triangular left factor.** If `A` is block
lower triangular for `b` and `p` picks out a set of indices that is down-closed for `b`, then the
square block of `A * B` on `p` is the product of the square blocks of `A` and `B` on `p`. -/
public theorem BlockTriangular.toSquareBlockProp_mul_of_toDual [NonUnitalNonAssocSemiring R]
    {A : Matrix m m R} (hA : A.BlockTriangular (toDual ∘ b)) {p : m → Prop} [DecidablePred p]
    (hp : ∀ ⦃i j⦄, b j ≤ b i → p i → p j) (B : Matrix m m R) :
    (A * B).toBlock p p = A.toBlock p p * B.toBlock p p := by
  ext i j
  simp only [toBlock_apply, Matrix.mul_apply]
  refine (Fintype.sum_subtype_add_sum_subtype p fun k => A i k * B k j).symm.trans ?_
  rw [Fintype.sum_eq_zero (fun k : {k // ¬p k} => A i k * B k j) fun k => ?_, add_zero]
  have hik : b i < b k := lt_of_not_ge fun h => k.property (hp h i.property)
  rw [hA (toDual_lt_toDual.mpr hik), zero_mul]

/-- **Leading blocks of a product with a block upper triangular right factor.** If `A` is block
upper triangular for `b` and `p` picks out a set of indices that is down-closed for `b`, then the
square block of `B * A` on `p` is the product of the square blocks of `B` and `A` on `p`. -/
public theorem BlockTriangular.toSquareBlockProp_mul [NonUnitalNonAssocSemiring R]
    {A : Matrix m m R} (hA : A.BlockTriangular b) {p : m → Prop} [DecidablePred p]
    (hp : ∀ ⦃i j⦄, b j ≤ b i → p i → p j) (B : Matrix m m R) :
    (B * A).toBlock p p = B.toBlock p p * A.toBlock p p := by
  ext i j
  simp only [toBlock_apply, Matrix.mul_apply]
  refine (Fintype.sum_subtype_add_sum_subtype p fun k => B i k * A k j).symm.trans ?_
  rw [Fintype.sum_eq_zero (fun k : {k // ¬p k} => B i k * A k j) fun k => ?_, add_zero]
  rw [hA (lt_of_not_ge fun h => k.property (hp h j.property)), mul_zero]

/-- A rectangular submatrix on initial segments of the rows and columns of `L * X * U`
can be computed using only those rows and columns. The row and column embeddings need not
have the same domain. -/
public theorem submatrix_mul_mul_of_isLowerTriangular_of_isUpperTriangular
    {m n p q R : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [LinearOrder m] [LinearOrder n] [NonUnitalNonAssocSemiring R]
    {L : Matrix m m R} {U : Matrix n n R} (X : Matrix m n R)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (r : p ↪ m) (c : q ↪ n)
    (hr : IsLowerSet (Set.range r)) (hc : IsLowerSet (Set.range c)) :
    (L * X * U).submatrix r c = L.submatrix r r * X.submatrix r c * U.submatrix c c := by
  have hleft := submatrix_mul_of_injective L X r r c r.injective fun i j hj ↦
    hr (le_of_not_gt fun h ↦ hj (hL h)) ⟨i, rfl⟩
  have hright := submatrix_mul_of_injective_right (L * X) U r c c c.injective fun j k hj ↦
    hc (le_of_not_gt fun h ↦ hj (hU h)) ⟨k, rfl⟩
  rw [hright, hleft]

/-- If every leading block of `M` has a unit determinant, so does every leading block on a strict
initial segment `{j | b j < b i}`: that segment is either empty or a leading segment itself. -/
public theorem isUnit_det_toSquareBlockProp_lt [DecidableEq m] [CommRing R] (M : Matrix m m R)
    (hM : ∀ i, IsUnit (M.toBlock (fun j => b j ≤ b i) (fun j => b j ≤ b i)).det) (i : m) :
    IsUnit (M.toBlock (fun j => b j < b i) (fun j => b j < b i)).det := by
  rcases isEmpty_or_nonempty {j // b j < b i} with _ | _
  · simp
  obtain ⟨k, hk⟩ := Finite.exists_max fun j : {j // b j < b i} => b j
  rw [det_toBlock_congr (q := fun j => b j ≤ b k) rfl fun j =>
    ⟨fun hj => hk ⟨j, hj⟩, fun hj => hj.trans_lt k.property⟩]
  exact hM k

variable [DecidableEq m] [CommRing R] {A L M U : Matrix m m R} {p : m → Prop} [DecidablePred p]

/-- **Minors of `L * M * U` on down-closed sets.** For a block lower triangular `L` and a block
upper triangular `U`, the determinant of the square block of `L * M * U` on a down-closed set of
indices is the product of the determinants of the square blocks of `L`, `M` and `U`. -/
public theorem det_toSquareBlockProp_mul_mul (hL : L.BlockTriangular (toDual ∘ b))
    (hU : U.BlockTriangular b) (hp : ∀ ⦃i j⦄, b j ≤ b i → p i → p j) :
    ((L * M * U).toBlock p p).det =
      (L.toBlock p p).det * (M.toBlock p p).det * (U.toBlock p p).det := by
  rw [hU.toSquareBlockProp_mul hp, hL.toSquareBlockProp_mul_of_toDual hp, det_mul, det_mul]

/-- A leading block of a block upper triangular matrix with unit determinant also has unit
determinant. The set of indices may be any down-closed union of blocks. -/
public theorem BlockTriangular.isUnit_det_toSquareBlockProp (hA : A.BlockTriangular b)
    (hdet : IsUnit A.det) (hp : ∀ ⦃i j⦄, b j ≤ b i → p i → p j) :
    IsUnit (A.toBlock p p).det := by
  rw [twoBlockTriangular_det A p fun i hi j hj =>
    hA (lt_of_not_ge fun hij => hi (hp hij hj))] at hdet
  exact isUnit_of_mul_isUnit_left hdet

/-- A leading block of a block lower triangular matrix with unit determinant also has unit
determinant. The set of indices may be any down-closed union of blocks. -/
public theorem BlockTriangular.isUnit_det_toSquareBlockProp_of_toDual
    (hA : A.BlockTriangular (toDual ∘ b)) (hdet : IsUnit A.det)
    (hp : ∀ ⦃i j⦄, b j ≤ b i → p i → p j) :
    IsUnit (A.toBlock p p).det := by
  rw [twoBlockTriangular_det' A p fun i hi j hj =>
    hA (toDual_lt_toDual.mpr (lt_of_not_ge fun hij => hj (hp hij hi)))] at hdet
  exact isUnit_of_mul_isUnit_left hdet

/-- Invertible block lower triangular left factors and invertible block upper triangular right
factors preserve the unit-determinant test on every down-closed union of blocks. No hypothesis
on the middle matrix is required. -/
public theorem isUnit_det_toSquareBlockProp_mul_mul_iff
    (hL : L.BlockTriangular (toDual ∘ b)) (hU : U.BlockTriangular b)
    (hLdet : IsUnit L.det) (hUdet : IsUnit U.det)
    (hp : ∀ ⦃i j⦄, b j ≤ b i → p i → p j) :
    IsUnit ((L * M * U).toBlock p p).det ↔
      IsUnit (M.toBlock p p).det := by
  rw [hU.toSquareBlockProp_mul hp, hL.toSquareBlockProp_mul_of_toDual hp]
  simp only [det_mul, IsUnit.mul_iff,
    hL.isUnit_det_toSquareBlockProp_of_toDual hLdet hp,
    hU.isUnit_det_toSquareBlockProp hUdet hp, true_and, and_true]

/-- All leading block minors of `L * M * U` are units exactly when those of `M` are, if `L`
is invertible block lower triangular and `U` is invertible block upper triangular. This is the
leading-minor criterion for the block matrix big cell, invariant under its triangular factors. -/
public theorem forall_isUnit_det_toSquareBlockProp_le_mul_mul_iff
    (hL : L.BlockTriangular (toDual ∘ b)) (hU : U.BlockTriangular b)
    (hLdet : IsUnit L.det) (hUdet : IsUnit U.det) :
    (∀ i, IsUnit ((L * M * U).toBlock (fun j => b j ≤ b i) (fun j => b j ≤ b i)).det) ↔
      ∀ i, IsUnit (M.toBlock (fun j => b j ≤ b i) (fun j => b j ≤ b i)).det := by
  exact forall_congr' fun _ => isUnit_det_toSquareBlockProp_mul_mul_iff hL hU hLdet hUdet
    fun _ _ hji hi => hji.trans hi

end LeadingBlocks

/-- Restricting the square block of `M` on `q` further to the indices satisfying `p` gives the
square block on `p` up to reindexing, so the two determinants agree when `p` implies `q`. -/
public theorem det_toBlock_toBlock_of_imp {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) {p q : m → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ ⦃i⦄, p i → q i) :
    ((M.toBlock q q).toBlock (fun i ↦ p i.val) fun i ↦ p i.val).det = (M.toBlock p p).det := by
  let e : {i : {i // q i} // p i.val} ≃ {i // p i} := Equiv.subtypeSubtypeEquivSubtype @h
  have he : (Subtype.val : {i // p i} → m) ∘ e = Subtype.val ∘ Subtype.val :=
    funext fun _ ↦ Equiv.subtypeSubtypeEquivSubtype_apply_coe ..
  simpa only [toBlock_def, submatrix_submatrix, he] using
    det_submatrix_equiv_self e (M.toBlock p p)

/-- A matrix that is both block upper triangular and block lower triangular for an injective
ranking `o` is diagonal. -/
public theorem eq_diagonal_of_blockTriangular {m α R : Type*} [DecidableEq m] [Zero R]
    [LinearOrder α] {o : m → α} {D : Matrix m m R} (ho : Function.Injective o)
    (hD : D.BlockTriangular o) (hD₁ : D.BlockTriangular (OrderDual.toDual ∘ o)) :
    D = diagonal D.diag := by
  have hDiag : D.IsDiag := fun {i j} hij ↦ by
    rcases lt_or_gt_of_ne (ho.ne hij) with hlt | hgt
    · exact hD₁ (OrderDual.toDual_lt_toDual.mpr hlt)
    · exact hD hgt
  exact hDiag.diagonal_diag.symm

/-- A square block of the diagonal matrix with one entry `v` at `a` and `1` elsewhere has
determinant `v` if `a` lies in the block, and `1` otherwise. -/
public theorem det_toSquareBlock_diagonal_mulSingle {m β R : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq β] [CommRing R] (b : m → β) (k : β) (a : m) (v : R) :
    ((diagonal (Pi.mulSingle a v)).toSquareBlock b k).det = if b a = k then v else 1 := by
  rw [toSquareBlock_def, toBlock_diagonal_self, det_diagonal]
  split_ifs with ha
  · rw [Fintype.prod_eq_single ⟨a, ha⟩ fun i hi ↦ ?_]
    · simp
    · have : i.val ≠ a := fun h ↦ hi (Subtype.ext h)
      simp [this]
  · refine Fintype.prod_eq_one _ fun i ↦ ?_
    have : i.val ≠ a := fun h ↦ ha (h ▸ i.property)
    simp [this]

/-- If every index has the label `ε`, the square block of `M` for the label `σ` has determinant
`det M` if `σ = ε`, and is empty otherwise. -/
public theorem det_toSquareBlock_of_forall_eq {m β R : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq β] [CommRing R] (M : Matrix m m R) {b : m → β} {ε : β} (hb : ∀ i, b i = ε)
    (σ : β) : (M.toSquareBlock b σ).det = if σ = ε then M.det else 1 := by
  split_ifs with h
  · subst h
    rw [← det_reindex_self (Equiv.subtypeUnivEquiv hb)]
    exact congrArg det (ext fun i j ↦ by simp [toSquareBlock_def])
  · have : IsEmpty {i // b i = σ} := ⟨fun i ↦ h (i.property.symm.trans (hb i))⟩
    exact det_isEmpty

/-- For the diagonal matrix `diag v`, the product over the labels `σ` of the powers `e σ` of the
determinants of its square blocks is `∏ i, v i ^ e (b i)`. -/
public theorem prod_det_toSquareBlock_diagonal_zpow {m β K : Type*} [Fintype m] [DecidableEq m]
    [Fintype β] [DecidableEq β] [Field K] (b : m → β) (v : m → K) (e : β → ℤ) :
    ∏ σ, ((diagonal v).toSquareBlock b σ).det ^ e σ = ∏ i, v i ^ e (b i) := by
  rw [← Fintype.prod_fiberwise b]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [toSquareBlock_def, toBlock_diagonal_self, det_diagonal, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [i.property]

/-- If every index has the label `ε`, the product over the labels `σ` of the powers `e σ` of the
determinants of the square blocks of `M` is `det M ^ e ε`, since the other blocks are empty. -/
public theorem prod_det_toSquareBlock_zpow_of_forall_eq {m β K : Type*} [Fintype m] [DecidableEq m]
    [Fintype β] [DecidableEq β] [Field K] (M : Matrix m m K) {b : m → β} {ε : β}
    (hb : ∀ i, b i = ε) (e : β → ℤ) :
    ∏ σ, (M.toSquareBlock b σ).det ^ e σ = M.det ^ e ε := by
  rw [Fintype.prod_eq_single ε fun σ hσ ↦ by simp [det_toSquareBlock_of_forall_eq M hb, hσ],
    det_toSquareBlock_of_forall_eq M hb, ite_eq_left rfl]

/-- An upper block triangular matrix intertwines the coordinate inclusion from a lower set
of block labels into any larger set of block labels. -/
public theorem BlockTriangular.submatrix_mul_inclusion {ι α R : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder α] [Semiring R] {b : ι → α} {A : Matrix ι ι R}
    (hA : A.BlockTriangular b) {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : IsLowerSet {a | p a}) (hpq : ∀ a, p a → q a) :
    (A.submatrix Subtype.val Subtype.val) *
        (1 : Matrix {i // q (b i)} {i // q (b i)} R).submatrix id
          (Subtype.map id (fun i ↦ hpq (b i)) : {i // p (b i)} → {i // q (b i)}) =
      (1 : Matrix {i // q (b i)} {i // q (b i)} R).submatrix id
        (Subtype.map id (fun i ↦ hpq (b i)) : {i // p (b i)} → {i // q (b i)}) *
          A.submatrix Subtype.val Subtype.val := by
  let e : {i // p (b i)} → {i // q (b i)} := Subtype.map id fun i ↦ hpq (b i)
  let J := (1 : Matrix {i // q (b i)} {i // q (b i)} R).submatrix id e
  let B : Matrix {i // q (b i)} {i // q (b i)} R := A.submatrix Subtype.val Subtype.val
  have he : Function.Injective e := Subtype.map_injective _ Function.injective_id
  have hB (i : {i // q (b i)}) (j : {i // p (b i)}) (hij : B i (e j) ≠ 0) :
      i ∈ Set.range e := by
    have hb : b i.val ≤ b j.val := le_of_not_gt fun h ↦ hij <| by
      simpa only [B, e, submatrix_apply, Subtype.map_coe, id] using hA h
    exact ⟨⟨i.val, hp hb j.property⟩, rfl⟩
  calc
    B * J = B.submatrix id e := by
      simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
        mul_submatrix_one (Equiv.refl _) e B
    _ = J * B.submatrix e e := by
      simpa only [Matrix.one_mul] using
        submatrix_mul_of_injective_right
          (1 : Matrix {i // q (b i)} {i // q (b i)} R) B id e e he hB
    _ = J * A.submatrix Subtype.val Subtype.val := by
      simp only [B, e, submatrix_submatrix, Subtype.val_comp_map, Function.id_comp]

end Matrix

/-- A diagonal matrix constant on each fiber has scalar diagonal blocks. -/
public theorem Matrix.toSquareBlock_diagonal_comp {ι α R : Type*} [DecidableEq ι] [Semiring R]
    (μ : ι → α) (f : α → R) (b : α) :
    (Matrix.diagonal (fun i ↦ f (μ i))).toSquareBlock μ b =
      f b • (1 : Matrix {i // μ i = b} {i // μ i = b} R) := by
  rw [Matrix.toSquareBlock_def, Matrix.toBlock_diagonal_self, Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  exact congrArg f i.property
