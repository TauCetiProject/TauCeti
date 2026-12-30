/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
public import TauCeti.LinearAlgebra.Matrix.Minor
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.Extension.Linear
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Algebra.Order.GroupWithZero.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Triangular.VanishesBelow
import TauCeti.Logic.Equiv.Basic
import TauCeti.Order.Preorder.Finite

/-!
# Triangular matrices

Mathlib's `Matrix.BlockTriangular` API computes determinants and inverses of triangular
matrices, and `Matrix.BlockTriangular.diag_mul` shows that on the diagonal a product of two
matrices, both block triangular for the same injective ranking into a linear order, multiplies
entrywise. This file supplies consequences that consumers keep needing, such as the diagonal of an
inverse or of a power, and the entrywise product formula for matrices triangular for a partial
order. It also proves uniqueness of a
lower-triangular Gram factor with positive diagonal, defines upper-unitriangular matrices, and
proves that strictly upper-triangular matrices are nilpotent, as are, more generally, matrices
vanishing wherever a ranking of the indices (not necessarily injective) fails to increase
strictly. A nonzero submodule invariant under a family of strictly upper-triangular matrices
contains a nonzero vector annihilated by the whole family.

The diagonal of an inverse is computed for `Matrix.BlockTriangular` with an injective ranking into
a linear order, and read off entrywise for `Matrix.IsUpperTriangular` and
`Matrix.IsLowerTriangular`; the diagonal of a power is stated for `Matrix.IsUpperTriangular`. The
partial-order product formula takes entrywise vanishing hypotheses `∀ s r, ¬ r ≤ s → Y s r = 0`
instead of a triangularity predicate. None of these goes through membership in the Borel
subalgebra, since there is no Lie theory in them, so they are available to modules with no
business importing Lie-algebra theory.

## Main results

* `Matrix.BlockTriangular.det_eq_prod_diag` — a matrix that is block triangular for an injective
  ranking of its indices has the product of its diagonal entries as determinant.
* `Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le` — a matrix that is triangular for a partial
  order on its indices has the product of its diagonal entries as determinant.
* `Matrix.det_eq_one_of_apply_eq_ite_of_le` — a matrix whose entry `(i, j)` is `δ_{ij}` whenever
  `b i ≤ b j`, for a ranking `b` into a linear order, has determinant one.
* `Matrix.BlockTriangular.principalMinor_eq_prod_diag` — a principal minor of a matrix triangular
  for an injective ranking is the product of the chosen diagonal entries.
* `Matrix.BlockTriangular.principalMinor_eq_prod_toSquareBlock` — a principal minor of a block
  triangular matrix is the product of principal minors of the diagonal blocks.
* `Matrix.BlockTriangular.diag_inv_mul_diag` — on the diagonal, the inverse of a matrix block
  triangular for an injective ranking inverts entrywise: `M⁻¹.diag * M.diag = 1`.
* `Matrix.StrictBlockTriangular.exists_apply_eq_ite` — for `M` strictly block triangular, some
  `Z` agrees with `1` on and below the diagonal blocks and above them has entries
  `q ((M * Z.map f) i k)`, by well-founded recursion downward in the level.
* `Matrix.mul_apply_eq_zero_of_not_le` and `Matrix.mul_apply_self_of_triangular` — products of
  matrices triangular for a partial order are triangular, with the pointwise product of the
  diagonals as diagonal.
* `Matrix.mulVec_apply_eq_zero_of_isUpperSet` and `Matrix.mulVec_apply_of_minimal` — a matrix
  triangular for a partial order preserves vectors supported on an upper set, and acts on the
  coordinate of a minimal element of the support by its diagonal entry.
* `Matrix.eq_of_forall_mulVec_eq_smul` — two joint eigenvectors, with the same eigenvalues, of a
  family of matrices triangular for a partial order are equal when, at every index where they
  differ, some eigenvalue minus the diagonal entry of its matrix is left regular.
* `Matrix.BlockTriangular.det_toSquareBlockProp_le_eq_mul_lt` — for an injective ranking `o`,
  `(D.toBlock (o · ≤ o k) (o · ≤ o k)).det = D k k * (D.toBlock (o · < o k) (o · < o k)).det`.
* `Matrix.IsLowerTriangular.eq_one_of_mul_transpose_self_eq_one` — a lower-triangular orthogonal
  matrix with nonnegative diagonal is the identity.
* `Matrix.IsUpperTriangular.submatrix_swap` — permuting rows and columns by an adjacent
  transposition `a ⋖ b` preserves upper triangularity when the `(a, b)` entry vanishes.
* `Matrix.IsUpperTriangular.reindex_of_forall_lt`, `Matrix.IsLowerTriangular.reindex_of_forall_lt`
  — renumbering rows and columns by a bijection preserves triangularity when the bijection keeps
  the order of the row and column of every nonzero entry off the diagonal.
* `Matrix.IsLowerTriangular.eq_of_mul_transpose_self_eq` — lower-triangular matrices with positive
  diagonal are determined by their product with their transpose.
* `Matrix.IsLowerTriangular.submatrix_mul` — the rows of `L * U` indexed by a lower set only see
  the principal submatrix of lower-triangular `L` on that set; in particular a leading principal
  submatrix of a lower-triangular Gram matrix is the Gram matrix of the corresponding submatrix.
* `Matrix.IsLowerTriangular.submatrix_mul_of_isUpperSet` — the columns of `U * L` indexed by an
  upper set only see the principal submatrix of lower-triangular `L` on that set.
* `Matrix.IsLowerTriangular.inv_submatrix_of_ordConnected` — on an order-connected set of
  indices, the principal submatrix of the inverse of an invertible lower-triangular matrix is the
  inverse of its principal submatrix.
* `Matrix.IsLowerTriangular.submatrix_inv_mul_transpose_of_isUpperSet` — on an upper set of
  indices, the principal submatrix of `(L Lᵀ)⁻¹` is `(L_{ee} L_{ee}ᵀ)⁻¹`.
* `Matrix.mul_apply_eq_sum_Iic_of_isLowerTriangular_of_isUpperTriangular` — an entry of a product
  of lower- and upper-triangular matrices is a sum over the columns at most both indices.
* `Matrix.IsLowerTriangular.mul_transpose_apply_eq_sum_Iic` — the Gram-matrix specialization.
* `Matrix.IsUpperTriangular.submatrix_mul` and `submatrix_pow` — restriction to order-connected
  index sets preserves multiplication and powers.
* `Matrix.pow_apply_diag_of_isUpperTriangular` — the diagonal of a power of an upper-triangular
  matrix is the corresponding power of the diagonal entry.
* `Matrix.isUpperUnitriangular_geom_sum_of_isUpperTriangular_of_diag_eq_zero` — the geometric
  series in a strictly upper-triangular matrix is upper unitriangular, for any truncation that is
  positive whenever the index type is inhabited, and
  `Matrix.isUpperUnitriangular_geom_sum_card_of_isUpperTriangular_of_diag_eq_zero` for the
  truncation at the size of the matrix.
* `Matrix.inv_apply_diag_mul_of_isUpperTriangular` — on the diagonal, the inverse inverts
  entrywise: `M⁻¹ i i * M i i = 1`.
* `Matrix.inv_apply_diag_of_isUpperTriangular` — where an upper-triangular matrix carries a `1`
  on the diagonal, so does its inverse.
* `Matrix.inv_apply_diag_mul_of_isLowerTriangular` and
  `Matrix.inv_apply_diag_of_isLowerTriangular` — the corresponding facts for lower-triangular
  matrices.
* `Matrix.IsUpperUnitriangular` — an upper-triangular matrix with diagonal one.
* `Matrix.IsUpperUnitriangular.ext` — upper-unitriangular matrices are determined by their
  entries strictly above the diagonal.
* `Matrix.IsUpperUnitriangular.submatrix` — selecting rows and columns by a strictly increasing
  map preserves upper unitriangularity.
* `Matrix.isUnit_det_of_isUpperTriangular_map` — a matrix whose image under a local ring
  homomorphism is upper triangular with unit diagonal has a unit determinant.
* `Matrix.exists_isUpperUnitriangular_mul_apply` — subtracting a combination of later rows
  from each row is left multiplication by an upper-unitriangular matrix.
* `Matrix.IsUpperUnitriangular.det_eq_one` and `Matrix.IsUpperUnitriangular.isUnit_det` — an
  upper-unitriangular matrix has determinant one, in particular a unit.
* `Matrix.isLowerTriangular_iff` — a matrix is lower triangular when its entries above the
  diagonal vanish.
* `Matrix.IsLowerTriangular.det_eq_one` — a lower-triangular matrix with diagonal one has
  determinant one.
* `Matrix.abs_inv_apply_le_add_sum_of_isLowerTriangular`,
  `Matrix.sum_abs_inv_apply_le_two_pow_of_isLowerTriangular` — for a lower-triangular matrix over
  an ordered ring with diagonal one and entries below the diagonal of absolute value at most `1`,
  `|(B⁻¹)ₙᵢ| ≤ δₙᵢ + ∑_{k<n} |(B⁻¹)ₖᵢ|`, and column `i` of `B⁻¹` has `ℓ¹` norm at most
  `2^(M−1−i)`.
* `Matrix.IsUpperUnitriangular.diagonal_mul_mul_diagonal` — conjugation by an invertible diagonal
  matrix preserves upper-unitriangular matrices.
* `Matrix.IsUpperUnitriangular.mul`, `Matrix.IsUpperUnitriangular.pow` and
  `Matrix.IsUpperUnitriangular.inv` — upper-unitriangular matrices are closed under products,
  natural powers and, over a commutative ring, inverses.
* `Matrix.IsUpperUnitriangular.mul_single_of_isBot`,
  `Matrix.IsUpperUnitriangular.single_mul_of_isTop` — upper-unitriangular factors absorb a matrix
  unit `Eᵢⱼ` whose row is the least index, respectively whose column is the greatest, and
  `Matrix.IsUpperUnitriangular.eq_one_add_single` — an upper-unitriangular matrix vanishing away
  from the diagonal and one off-diagonal position `(i, j)` is `1 + t Eᵢⱼ`.
* `Matrix.isNilpotent_of_weight_lt`: a strict increase of weights implies nilpotency.
* `Matrix.isNilpotent_of_apply_eq_zero_of_le` — a matrix that is strictly block triangular for a
  ranking of its indices, not necessarily injective, is nilpotent.
* `Matrix.StrictBlockTriangular.mul_eq_zero` — the product of two strictly block triangular
  matrices for the same partition of the indices into two blocks vanishes.
* `Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero` and
  `Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero` — a strictly upper-triangular
  matrix is nilpotent: its power at the cardinality of the index type vanishes.
* `Matrix.IsUpperUnitriangular.isNilpotent_sub_one` — subtracting the identity from an
  upper-unitriangular matrix gives a nilpotent matrix.
* `Matrix.exists_ne_zero_forall_mulVec_eq_zero_of_invariant_submodule` — a nonzero submodule
  invariant under a family of strictly upper-triangular matrices contains a nonzero vector
  annihilated by the whole family.
* `Matrix.BlockTriangular.isIdempotentElem_blockDiagonalPart` — the block-diagonal part of a
  block triangular idempotent is idempotent. The projection `Matrix.blockDiagonalPart` is defined
  in `TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart`.
* `Matrix.updateCol_mul_updateCol_apply_of_lt` — replacing the same column of both factors of a
  product with an upper-triangular right factor leaves the earlier columns of the product
  unchanged.
* `Matrix.exists_sum_mul_eq_of_isUpperUnitriangular` — a unitriangular system on a set of rows has
  a solution supported on the rows together with one further index, equal to one there.
* `TauCeti.isUpperTriangular_transvection_iff` — a transvection with its off-diagonal entry
  strictly below the diagonal is upper triangular exactly when its parameter vanishes.
* `TauCeti.vecMul_injective_of_submatrix_isUpperTriangular` — over a ring without zero divisors, a
  rectangular matrix has injective row multiplication when a square column selection is upper
  triangular with nonzero diagonal.
* `TauCeti.unitDiagonalMatrixOfEntries` — the matrix with diagonal entries `1`, prescribed
  entries at the off-diagonal pairs satisfying a predicate and all other entries `0`, with its
  evaluation lemmas `TauCeti.unitDiagonalMatrixOfEntries_apply_of_mem`, `_apply_self` and
  `_apply_of_notMem`, and `TauCeti.isUpperUnitriangular_unitDiagonalMatrixOfEntries` — it is
  upper unitriangular when the pairs satisfying the predicate lie above the diagonal.

## References

`Matrix.StrictBlockTriangular.exists_apply_eq_ite` is adapted from
`New.Grading.exists_matrix_eq_ite_of_sub_one_lowers` in the Lean project grh-lean, also called
riemann-hypothesis (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file `src/Lib/Weil/Periods/BesselIntegral.lean`, for any strictly block triangular matrix,
level and entry map.

`Matrix.BlockTriangular.principalMinor_eq_prod_toSquareBlock` generalizes a step in the proof of
`New.Orbital.prod_weightMinors_toSquareBlock` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
-/

public section

namespace Matrix

/-- In a finite triangular system, right-regular diagonal entries force every coefficient
of a vanishing row combination to be zero. The ranking need not be injective: entries
between distinct indices of equal rank must also vanish. -/
theorem forall_eq_zero_of_sum_mul_eq_zero {R ι α : Type*}
    [NonUnitalNonAssocSemiring R] [Fintype ι] [LinearOrder α]
    (a : Matrix ι ι R) (rank : ι → α) (ha : ∀ w, IsRightRegular (a w w))
    (hs : ∀ w v, rank w ≤ rank v → v ≠ w → a w v = 0)
    (g : ι → R) (hc : ∀ v, ∑ w, g w * a w v = 0) : ∀ w, g w = 0 := by
  classical
  intro w
  by_contra hw
  obtain ⟨v, hv, hmax⟩ := (Finset.univ.filter (fun v => g v ≠ 0)).exists_max_image
    rank ⟨w, by simp [hw]⟩
  have hv' : g v ≠ 0 := (Finset.mem_filter.mp hv).2
  have hz : ∑ w, g w * a w v = g v * a v v := by
    apply Finset.sum_eq_single v
    · intro w _ hwv
      by_cases hgw : g w = 0
      · simp [hgw]
      · rw [hs w v (hmax w (by simp [hgw])) (Ne.symm hwv), mul_zero]
    · simp
  have hzero : g v * a v v = 0 := hz.symm.trans (hc v)
  exact hv' ((ha v).mul_right_eq_zero_iff.mp hzero)

variable {R : Type*} {m : Type*}

/-- A matrix that is block triangular for an injective ranking of its indices has the product of
its diagonal entries as determinant: an injective ranking cuts it into singleton blocks. -/
theorem BlockTriangular.det_eq_prod_diag {ι α S : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing S] {N : Matrix ι ι S} {b : ι → α} (hN : N.BlockTriangular b)
    (hb : Function.Injective b) : N.det = ∏ i, N i i := by
  rw [hN.det, Finset.prod_image fun x _ y _ hxy ↦ hb hxy]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let _ : Unique {j // b j = b i} := ⟨⟨⟨i, rfl⟩⟩, fun j ↦ Subtype.ext (hb j.property)⟩
  exact det_unique _

/-- A square matrix whose entry `(i, j)` vanishes unless `j ≤ i`, for a partial order on its
indices, has the product of its diagonal entries as determinant. -/
theorem det_eq_prod_diag_of_apply_eq_zero_of_not_le {m S : Type*} [Fintype m] [DecidableEq m]
    [PartialOrder m] [CommRing S] {N : Matrix m m S} (hN : ∀ i j, ¬ j ≤ i → N i j = 0) :
    N.det = ∏ i, N i i := by
  refine BlockTriangular.det_eq_prod_diag
    (b := fun i ↦ OrderDual.toDual (toLinearExtension i)) (fun i j hij ↦ hN i j fun hji ↦ ?_)
    fun _ _ h ↦ h
  exact (toLinearExtension.monotone hji).not_gt (OrderDual.toDual_lt_toDual.mp hij)

/-- A square matrix whose entry `(i, j)` is `δ_{ij}` whenever `b i ≤ b j`, for a ranking `b` of
its indices in a linear order, has determinant one: it is block lower triangular for `b`, with
identity diagonal blocks. -/
theorem det_eq_one_of_apply_eq_ite_of_le {ι α S : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing S] {N : Matrix ι ι S} (b : ι → α)
    (hN : ∀ i j, b i ≤ b j → N i j = if i = j then 1 else 0) : N.det = 1 := by
  have hb : N.BlockTriangular (OrderDual.toDual ∘ b) := fun i j hij ↦ by
    rw [hN i j hij.le, ite_eq_right]
    exact fun h ↦ hij.ne (congrArg _ h).symm
  rw [hb.det]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have h1 : N.toSquareBlock (OrderDual.toDual ∘ b) k = 1 := by
    ext i j
    rw [toSquareBlock_def, toBlock_apply, Matrix.one_apply,
      hN _ _ (j.property.trans i.property.symm).le]
    simp only [Subtype.ext_iff]
  rw [h1, det_one]

/-- A principal minor of a matrix that is block triangular for an injective ranking of its
indices is the product of the chosen diagonal entries. -/
theorem BlockTriangular.principalMinor_eq_prod_diag {ι S α : Type*} [DecidableEq ι] [CommRing S]
    [LinearOrder α] {b : Matrix ι ι S} {o : ι → α} (hb : b.BlockTriangular o)
    (ho : Function.Injective o) (s : Finset ι) : b.principalMinor s = ∏ a ∈ s, b a a := by
  rw [principalMinor_def,
    (hb.submatrix (f := Subtype.val)).det_eq_prod_diag (ho.comp Subtype.val_injective),
    ← Finset.prod_coe_sort s]
  simp only [submatrix_apply]

/-- A principal minor of a block triangular matrix is the product of the principal minors of the
diagonal blocks, each on the part of the index set that lies in the block. -/
theorem BlockTriangular.principalMinor_eq_prod_toSquareBlock {ι S α : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing S] [LinearOrder α] [Fintype α] {A : Matrix ι ι S} {b : ι → α}
    (hA : A.BlockTriangular b) (s : Finset ι) :
    A.principalMinor s = ∏ a, (A.toSquareBlock b a).principalMinor {i | (i : ι) ∈ s} := by
  have hs : (A.submatrix (Subtype.val : s → ι) Subtype.val).BlockTriangular
      (b ∘ (Subtype.val : s → ι)) := hA.submatrix
  rw [principalMinor_def, hs.det_fintype]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  -- Both sides are the principal minor of `A` on the indices of `s` with label `a`. A diagonal
  -- block is by definition a submatrix.
  have hblock : A.toSquareBlock b a = A.submatrix (Function.Embedding.subtype fun i ↦ b i = a)
      (Function.Embedding.subtype fun i ↦ b i = a) := rfl
  rw [det_toSquareBlock_eq_principalMinor, hblock, principalMinor_submatrix,
    ← Function.Embedding.coe_subtype, principalMinor_submatrix]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter_univ, Function.comp_apply]
  simp [and_comm]

/-- On the diagonal, the inverse of a matrix with unit determinant that is block triangular for an
injective ranking inverts entrywise: `M⁻¹.diag * M.diag = 1`. -/
theorem BlockTriangular.diag_inv_mul_diag {ι α S : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing S] {M : Matrix ι ι S} {b : ι → α} (hb : Function.Injective b)
    (hM : M.BlockTriangular b) (hdet : IsUnit M.det) : M⁻¹.diag * M.diag = 1 := by
  let _ := invertibleOfIsUnitDet M hdet
  rw [← (blockTriangular_inv_of_blockTriangular hM).diag_mul hb hM, nonsing_inv_mul M hdet,
    diag_one]

/-- Lower triangularity for a partial order on the indices is preserved by products. -/
theorem mul_apply_eq_zero_of_not_le {T R : Type*} [Fintype T] [Preorder T]
    [NonUnitalNonAssocSemiring R] {Y Z : Matrix T T R} (hY : ∀ s r, ¬ r ≤ s → Y s r = 0)
    (hZ : ∀ s r, ¬ r ≤ s → Z s r = 0) {s r : T} (hrs : ¬ r ≤ s) : (Y * Z) s r = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hks : k ≤ s
  · rw [hZ k r fun hrk ↦ hrs (hrk.trans hks), mul_zero]
  · rw [hY s k hks, zero_mul]

/-- The diagonal of a product of matrices that are lower triangular for a partial order on the
indices is the product of the diagonals. -/
theorem mul_apply_self_of_triangular {T R : Type*} [Fintype T] [PartialOrder T]
    [NonUnitalNonAssocSemiring R] {Y Z : Matrix T T R} (hY : ∀ s r, ¬ r ≤ s → Y s r = 0)
    (hZ : ∀ s r, ¬ r ≤ s → Z s r = 0) (t : T) : (Y * Z) t t = Y t t * Z t t := by
  -- both matrices are block triangular for the injective ranking by a linear extension
  have hlin : ∀ {s r : T}, OrderDual.toDual (toLinearExtension r) <
      OrderDual.toDual (toLinearExtension s) → ¬ r ≤ s := fun h hrs ↦
    (toLinearExtension.monotone hrs).not_gt (OrderDual.toDual_lt_toDual.mp h)
  simpa only [Pi.mul_apply, diag_apply] using
    congrFun (BlockTriangular.diag_mul (b := fun i ↦ OrderDual.toDual (toLinearExtension i))
      (fun _ _ h ↦ h) (fun s r h ↦ hY s r (hlin h)) (fun s r h ↦ hZ s r (hlin h))) t

/-- A matrix that is lower triangular for a partial order on the indices maps a vector supported
on an upper set to a vector supported on that upper set. -/
theorem mulVec_apply_eq_zero_of_isUpperSet {T R : Type*} [Fintype T] [LE T]
    [NonUnitalNonAssocSemiring R] {Y : Matrix T T R} (hY : ∀ s r, ¬ r ≤ s → Y s r = 0)
    {U : Set T} (hU : IsUpperSet U) {v : T → R}
    (hv : ∀ s, s ∉ U → v s = 0) {s : T} (hs : s ∉ U) : (Y *ᵥ v) s = 0 := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr : r ∈ U
  · rw [hY s r fun hrs ↦ hs (hU hrs hr), zero_mul]
  · rw [hv r hr, mul_zero]

/-- A matrix that is lower triangular for a partial order on the indices acts on the coordinate
of a minimal element of the support of a vector by its diagonal entry. -/
theorem mulVec_apply_of_minimal {T R : Type*} [Fintype T] [LE T]
    [NonUnitalNonAssocSemiring R] {Y : Matrix T T R}
    (hY : ∀ s r, ¬ r ≤ s → Y s r = 0) {U : Set T} {v : T → R} (hv : ∀ s, s ∉ U → v s = 0)
    {m : T} (hm : ∀ r ∈ U, r ≤ m → r = m) : (Y *ᵥ v) m = Y m m * v m := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_single m (fun r _ hrm ↦ ?_) (by simp)
  by_cases hr : r ∈ U
  · rw [hY m r fun hrm' ↦ hrm (hm r hr hrm'), zero_mul]
  · rw [hv r hr, mul_zero]

/-- **Uniqueness of joint eigenvectors of triangular matrices**: let every `X i` be lower
triangular for a partial order on the indices, and let `v` and `w` be joint eigenvectors of the
`X i` with the same eigenvalues `c i`. If at every index `u` where `v` and `w` differ some
`c i - X i u u` is left regular, then `v = w`. The matrices need not commute. -/
theorem eq_of_forall_mulVec_eq_smul {ι T R : Type*} [Fintype T] [PartialOrder T]
    [NonUnitalNonAssocRing R] {X : ι → Matrix T T R} (hX : ∀ i s r, ¬ r ≤ s → X i s r = 0)
    {c : ι → R} {v w : T → R} (hsep : ∀ u, v u ≠ w u → ∃ i, IsLeftRegular (c i - X i u u))
    (hv : ∀ i, X i *ᵥ v = c i • v) (hw : ∀ i, X i *ᵥ w = c i • w) : v = w := by
  by_contra hne
  obtain ⟨m, hm⟩ := {s | v s ≠ w s}.toFinite.exists_minimal (Function.ne_iff.1 hne)
  obtain ⟨i, hi⟩ := hsep m hm.prop
  have key := mulVec_apply_of_minimal (hX i) (U := {s | v s ≠ w s}) (v := v - w)
    (fun s hs ↦ sub_eq_zero.2 (not_not.1 hs)) (fun r hr hrm ↦ hm.eq_of_le hr hrm)
  rw [mulVec_sub, hv i, hw i, ← smul_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at key
  exact hm.prop (sub_eq_zero.1 (hi.mul_left_eq_zero_iff.1 (by rw [sub_mul, key, sub_self])))

/-- For a block-triangular matrix `D` with an injective ranking `o`, the closed initial-segment
minor at `k` equals `D k k` times the strict initial-segment minor at `k`. -/
theorem BlockTriangular.det_toSquareBlockProp_le_eq_mul_lt {m α R : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [LinearOrder α] {o : m → α} {D : Matrix m m R}
    (ho : Function.Injective o) (hD : D.BlockTriangular o) (k : m) :
    (D.toBlock (fun j ↦ o j ≤ o k) (fun j ↦ o j ≤ o k)).det =
      D k k * (D.toBlock (fun j ↦ o j < o k) (fun j ↦ o j < o k)).det := by
  have hD_le : (D.toBlock (fun j ↦ o j ≤ o k) (fun j ↦ o j ≤ o k)).det = ∏ j : {j // o j ≤ o k},
      D j j :=
    hD.submatrix.det_eq_prod_diag (ho.comp Subtype.val_injective)
  have hD_lt : (D.toBlock (fun j ↦ o j < o k) (fun j ↦ o j < o k)).det = ∏ j : {j // o j < o k},
      D j j :=
    hD.submatrix.det_eq_prod_diag (ho.comp Subtype.val_injective)
  rw [hD_le, hD_lt, Finset.prod_subtype_le_eq_mul_lt ho (fun j ↦ D j j) k]

/-- A square matrix is upper unitriangular when it is upper triangular and every diagonal entry
is one. -/
def IsUpperUnitriangular [LT m] [Zero R] [One R] (M : Matrix m m R) : Prop :=
  M.IsUpperTriangular ∧ ∀ i, M i i = 1

/-- Upper unitriangularity consists of upper triangularity and diagonal entries equal to one. -/
theorem isUpperUnitriangular_def [LT m] [Zero R] [One R] (M : Matrix m m R) :
    M.IsUpperUnitriangular ↔ M.IsUpperTriangular ∧ ∀ i, M i i = 1 :=
  Iff.rfl

/-- A matrix is upper unitriangular exactly when its entries strictly below the diagonal vanish
and its diagonal entries are one. -/
theorem isUpperUnitriangular_iff [LT m] [Zero R] [One R] (M : Matrix m m R) :
    M.IsUpperUnitriangular ↔ (∀ ⦃i j⦄, j < i → M i j = 0) ∧ ∀ i, M i i = 1 :=
  Iff.rfl

/-- An upper-unitriangular matrix is upper triangular. -/
theorem IsUpperUnitriangular.isUpperTriangular [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) : M.IsUpperTriangular :=
  (isUpperUnitriangular_def M).1 hM |>.1

/-- Every diagonal entry of an upper-unitriangular matrix is one. -/
theorem IsUpperUnitriangular.apply_diag [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) (i : m) : M i i = 1 :=
  ((isUpperUnitriangular_def M).1 hM).2 i

/-- Subtracting the identity preserves upper triangularity of an upper-unitriangular matrix. -/
theorem IsUpperUnitriangular.isUpperTriangular_sub_one [Preorder m] [DecidableEq m]
    [AddGroupWithOne R] {M : Matrix m m R} (hM : M.IsUpperUnitriangular) :
    (M - 1).IsUpperTriangular :=
  hM.isUpperTriangular.sub blockTriangular_one

/-- Subtracting the identity from an upper-unitriangular matrix gives a zero diagonal. -/
theorem IsUpperUnitriangular.sub_one_apply_diag [LT m] [DecidableEq m] [AddGroupWithOne R]
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) (i : m) : (M - 1) i i = 0 := by
  simp [hM.apply_diag]

/-- Selecting rows and columns by the same strictly increasing map preserves upper
triangularity. -/
theorem IsUpperTriangular.submatrix_of_strictMono {n : Type*} [Preorder m] [Preorder n]
    [Zero R]
    {M : Matrix m m R} (hM : M.IsUpperTriangular) {f : n → m} (hf : StrictMono f) :
    (M.submatrix f f).IsUpperTriangular :=
  fun _ _ hij ↦ hM (hf hij)

/-- Permuting rows and columns by an adjacent transposition keeps an upper-triangular matrix
upper triangular when the entry in the swapped position vanishes. -/
theorem IsUpperTriangular.submatrix_swap [LinearOrder m] [Zero R] {a b : m} (hab : a ⋖ b)
    {M : Matrix m m R} (hM : M.IsUpperTriangular) (hM0 : M a b = 0) :
    (M.submatrix (Equiv.swap a b) (Equiv.swap a b)).IsUpperTriangular := by
  intro i j hji
  by_cases h : j = a ∧ i = b
  · obtain ⟨rfl, rfl⟩ := h
    simpa using hM0
  · exact hM (Equiv.swap_apply_lt_swap_apply hab hji h)

/-- Renumbering rows and columns by the same bijection `e` keeps an upper-triangular matrix upper
triangular when `e` increases from the row to the column of every nonzero entry above the
diagonal. -/
theorem IsUpperTriangular.reindex_of_forall_lt {n : Type*} [LinearOrder m] [Preorder n] [Zero R]
    {M : Matrix m m R} (hM : M.IsUpperTriangular) {e : m ≃ n}
    (he : ∀ i j, i < j → M i j ≠ 0 → e i < e j) : (reindex e e M).IsUpperTriangular := by
  intro a b hba
  rw [reindex_apply, submatrix_apply]
  by_contra h
  rcases lt_trichotomy (e.symm a) (e.symm b) with hab | hab | hab
  · exact (he _ _ hab h).asymm (by simpa using hba)
  · exact hba.ne (e.symm.injective hab).symm
  · exact h (hM hab)

/-- Renumbering rows and columns by the same bijection `e` keeps a lower-triangular matrix lower
triangular when `e` increases from the column to the row of every nonzero entry below the
diagonal. -/
theorem IsLowerTriangular.reindex_of_forall_lt {n : Type*} [LinearOrder m] [Preorder n] [Zero R]
    {M : Matrix m m R} (hM : M.IsLowerTriangular) {e : m ≃ n}
    (he : ∀ i j, j < i → M i j ≠ 0 → e j < e i) : (reindex e e M).IsLowerTriangular := by
  intro a b hab
  rw [OrderDual.toDual_lt_toDual] at hab
  rw [reindex_apply, submatrix_apply]
  by_contra h
  rcases lt_trichotomy (e.symm a) (e.symm b) with hab' | hab' | hab'
  · exact h (hM (OrderDual.toDual_lt_toDual.2 hab'))
  · exact hab.ne (e.symm.injective hab')
  · exact (he _ _ hab' h).asymm (by simpa using hab)

/-- Selecting the same strictly increasing family of rows and columns preserves upper
unitriangularity. In particular, this applies to principal submatrices and order-preserving
reindexing. -/
theorem IsUpperUnitriangular.submatrix {n : Type*} [Preorder m] [Preorder n] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) {f : n → m} (hf : StrictMono f) :
    (M.submatrix f f).IsUpperUnitriangular :=
  ⟨hM.isUpperTriangular.submatrix_of_strictMono hf, fun i ↦ hM.apply_diag (f i)⟩

/-- Two upper-unitriangular matrices are equal if their entries strictly above the diagonal
agree. -/
theorem IsUpperUnitriangular.ext [LinearOrder m] [Zero R] [One R] {M N : Matrix m m R}
    (hM : M.IsUpperUnitriangular) (hN : N.IsUpperUnitriangular)
    (h : ∀ i j, i < j → M i j = N i j) : M = N := by
  ext i j
  by_cases hij : i < j
  · exact h i j hij
  · obtain hji | rfl := lt_or_eq_of_le (le_of_not_gt hij)
    · exact (hM.isUpperTriangular hji).trans (hN.isUpperTriangular hji).symm
    · exact (hM.apply_diag _).trans (hN.apply_diag _).symm

/-- The determinant of an upper-unitriangular matrix is one. -/
theorem IsUpperUnitriangular.det_eq_one [Fintype m] [DecidableEq m] [LinearOrder m] [CommRing R]
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) : M.det = 1 := by
  rw [det_of_isUpperTriangular hM.isUpperTriangular]
  exact Finset.prod_eq_one fun i _ ↦ hM.apply_diag i

/-- The determinant of an upper-unitriangular matrix is a unit. -/
theorem IsUpperUnitriangular.isUnit_det [Fintype m] [DecidableEq m] [LinearOrder m] [CommRing R]
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) : IsUnit M.det := by
  rw [hM.det_eq_one]
  exact isUnit_one

/-- A square matrix whose image under a local ring homomorphism `f` is upper triangular, with
units on the diagonal, has a unit determinant. -/
theorem isUnit_det_of_isUpperTriangular_map {n : Type*} [Fintype n] [DecidableEq n]
    [LinearOrder n] {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} [IsLocalHom f]
    {M : Matrix n n R}
    (htri : (M.map f).IsUpperTriangular)
    (hdiag : ∀ i, IsUnit (f (M i i))) : IsUnit M.det := by
  rw [← _root_.isUnit_map_iff f, RingHom.map_det, RingHom.mapMatrix_apply,
    det_of_isUpperTriangular htri, IsUnit.prod_univ_iff]
  exact hdiag

/-- The identity matrix is upper unitriangular. -/
@[simp]
theorem isUpperUnitriangular_one [Preorder m] [DecidableEq m] [Zero R] [One R] :
    IsUpperUnitriangular (1 : Matrix m m R) := by
  refine ⟨blockTriangular_one, ?_⟩
  simp

/-- Applying a zero- and one-preserving map entrywise preserves upper-unitriangular matrices. -/
theorem IsUpperUnitriangular.map {S F : Type*} [LT m] [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F)
    {M : Matrix m m R} (hM : M.IsUpperUnitriangular) :
    (M.map f).IsUpperUnitriangular := by
  refine ⟨hM.1.map f, fun i ↦ ?_⟩
  simp [hM.2 i]

/-- Conjugating an upper-unitriangular matrix by a diagonal matrix with inverse diagonal
`diagonal d * M * diagonal e`, `d i * e i = 1`, gives an upper-unitriangular matrix. -/
theorem IsUpperUnitriangular.diagonal_mul_mul_diagonal [Fintype m] [DecidableEq m] [LT m]
    [NonAssocSemiring R] {M : Matrix m m R} (hM : M.IsUpperUnitriangular) {d e : m → R}
    (hde : ∀ i, d i * e i = 1) : (diagonal d * M * diagonal e).IsUpperUnitriangular := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp [mul_diagonal, diagonal_mul, hM.isUpperTriangular hij]
  · simp [mul_diagonal, diagonal_mul, hM.apply_diag i, hde i]

section Nilpotence

variable {S : Type*} [Semiring S] {n : ℕ}

/-- For a strictly upper-triangular matrix, `(M ^ k) i j = 0` whenever `j < i + k`. -/
theorem pow_apply_eq_zero_of_isUpperTriangular_of_diag_eq_zero
    {M : Matrix (Fin n) (Fin n) S} (htri : M.IsUpperTriangular)
    (hdiag : ∀ i, M i i = 0) (k : ℕ) (i j : Fin n)
    (hji : j.val < i.val + k) : (M ^ k) i j = 0 := by
  have hM : VanishesBelow 1 M := vanishesBelow_iff.2 fun a b hba ↦ by
    obtain hba | hba := Nat.lt_succ_iff_lt_or_eq.1 hba
    · exact htri (Fin.lt_def.2 hba)
    · rw [Fin.ext hba]
      exact hdiag a
  exact (hM.pow k).apply_eq_zero (by omega)

/-- Let `M` be strictly block triangular for a ranking `b` of its indices: `M i j = 0` unless
`b i < b j`. An entry `(M ^ k) i j` is a sum over chains `i = z₀, …, z_k = j` with strictly
increasing ranks, all but the last ranked strictly below `j`, so it vanishes once `k` exceeds the
number of indices ranked strictly below `j`. -/
theorem pow_apply_eq_zero_of_apply_eq_zero_of_le [Fintype m] [DecidableEq m] {α : Type*}
    [LinearOrder α] {b : m → α} {M : Matrix m m S} (hM : ∀ i j, b j ≤ b i → M i j = 0) {k : ℕ}
    (i j : m) (hk : (Finset.univ.filter fun z ↦ b z < b j).card < k) : (M ^ k) i j = 0 := by
  induction k generalizing j with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : b l < b j
      · -- `l` is ranked below `j` but not below itself, so fewer indices are ranked below `l`.
        have hlt : (Finset.univ.filter fun z ↦ b z < b l).card <
            (Finset.univ.filter fun z ↦ b z < b j).card := by
          refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact hz.trans hl
          · have := hsub (by simpa using hl)
            simp at this
        rw [ih l (by omega), zero_mul]
      · rw [hM l j (not_lt.1 hl), mul_zero]

/-- A strictly block-triangular matrix, `M i j = 0` unless `b i < b j` for a ranking `b` of its
indices, has power equal to zero at the cardinality of its index type. -/
theorem pow_card_eq_zero_of_apply_eq_zero_of_le [Fintype m] [DecidableEq m] {α : Type*}
    [LinearOrder α] {b : m → α} {M : Matrix m m S} (hM : ∀ i j, b j ≤ b i → M i j = 0) :
    M ^ Fintype.card m = 0 := by
  ext i j
  refine pow_apply_eq_zero_of_apply_eq_zero_of_le hM i j ?_
  exact Finset.card_lt_univ_of_notMem (x := j) (by simp)

/-- A strictly block-triangular matrix, `M i j = 0` unless `b i < b j` for a ranking `b` of its
indices, is nilpotent. Neither commutativity of the entries nor injectivity of `b` is needed. -/
theorem isNilpotent_of_apply_eq_zero_of_le [Fintype m] [DecidableEq m] {α : Type*}
    [LinearOrder α] {b : m → α} {M : Matrix m m S} (hM : ∀ i j, b j ≤ b i → M i j = 0) :
    _root_.IsNilpotent M :=
  ⟨Fintype.card m, pow_card_eq_zero_of_apply_eq_zero_of_le hM⟩

/-- A matrix is nilpotent if its nonzero entries strictly increase a weight in a preorder. -/
theorem isNilpotent_of_weight_lt [Fintype m] [DecidableEq m] {A : Type*} [Preorder A]
    {X : Matrix m m S} (f : m → A) (hf : ∀ i j, X i j ≠ 0 → f i < f j) :
    IsNilpotent X := by
  obtain ⟨r, _, hr⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt f
  refine isNilpotent_of_apply_eq_zero_of_le (b := r) fun i j hij ↦ ?_
  exact not_not.mp fun h ↦ (hr i j (hf i j h)).not_ge hij

/-- The product of two strictly block triangular matrices for the same partition of the indices
into two blocks, given by a ranking `b : m → Bool`, vanishes. In particular a matrix supported on
the strictly upper off-diagonal block of a two-block partition squares to zero. -/
theorem StrictBlockTriangular.mul_eq_zero [Fintype m] {T : Type*} [NonUnitalNonAssocSemiring T]
    {b : m → Bool} {M N : Matrix m m T} (hM : M.StrictBlockTriangular b)
    (hN : N.StrictBlockTriangular b) : M * N = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases hk : b k with
  | false => rw [hM (hk ▸ Bool.false_le _), zero_mul]
  | true => rw [hN (hk ▸ Bool.le_true _), mul_zero]

/-- A strictly upper-triangular matrix has power equal to zero at the cardinality of its index
type. -/
theorem pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero [Fintype m] [LinearOrder m]
    {M : Matrix m m S} (htri : M.IsUpperTriangular) (hdiag : ∀ i, M i i = 0) :
    M ^ Fintype.card m = 0 :=
  pow_card_eq_zero_of_apply_eq_zero_of_le (b := id) fun i j hji ↦
    hji.lt_or_eq.elim (fun h ↦ htri h) fun h ↦ by
      obtain rfl : j = i := h
      exact hdiag j

/-- A strictly upper-triangular square matrix is nilpotent. -/
theorem isNilpotent_of_isUpperTriangular_of_diag_eq_zero [Fintype m] [LinearOrder m]
    {M : Matrix m m S} (htri : M.IsUpperTriangular) (hdiag : ∀ i, M i i = 0) :
    _root_.IsNilpotent M :=
  ⟨Fintype.card m, pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero htri hdiag⟩

end Nilpotence

section BlockDiagonalPart

variable {S α : Type*} {b : m → α}

variable [LinearOrder α]

theorem blockTriangular_blockDiagonalPart [Zero S] (M : Matrix m m S) :
    (M.blockDiagonalPart b).BlockTriangular b :=
  fun _ _ h ↦ by simp [h.ne']

/-- For a block triangular matrix, the difference from its block-diagonal part vanishes wherever
the ranking does not strictly increase from row to column. -/
theorem BlockTriangular.sub_blockDiagonalPart_apply_eq_zero_of_le [AddGroup S] {M : Matrix m m S}
    (hM : M.BlockTriangular b) ⦃i j : m⦄ (hij : b j ≤ b i) :
    (M - M.blockDiagonalPart b) i j = 0 := by
  rcases hij.lt_or_eq with h | h
  · simp [hM h, h.ne']
  · simp [h]

/-- The block-diagonal part of a block triangular idempotent matrix is idempotent. -/
theorem BlockTriangular.isIdempotentElem_blockDiagonalPart [NonUnitalNonAssocSemiring S] [Fintype m]
    {M : Matrix m m S}
    (hM : M.BlockTriangular b) (hMM : IsIdempotentElem M) :
    IsIdempotentElem (M.blockDiagonalPart b) := by
  rw [IsIdempotentElem]
  ext i j
  rw [Matrix.mul_apply, blockDiagonalPart_apply]
  split_ifs with hij
  · -- Only the indices `l` of the rank of `i` and `j` contribute to `(M * M) i j`.
    conv_rhs => rw [← hMM.eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [blockDiagonalPart_apply, blockDiagonalPart_apply]
    by_cases hl : b i = b l
    · rw [ite_eq_left hl, ite_eq_left (hl ▸ hij)]
    · rw [ite_eq_right hl, zero_mul]
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hM (show b j < b l from hij ▸ h), mul_zero]
      · rw [hM h, zero_mul]
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [blockDiagonalPart_apply, blockDiagonalPart_apply]
    split_ifs with h1 h2 <;> simp_all

end BlockDiagonalPart

variable [NonUnitalNonAssocSemiring R] {n : Type*} [Fintype n] [LinearOrder n]
  {A B : Matrix n n R}

/-- An upper-triangular matrix keeps a column vector zero from an index on: if `w` vanishes at
every index `≥ j`, then so does `A *ᵥ w` at `j`. -/
theorem IsUpperTriangular.mulVec_apply_eq_zero (hA : A.IsUpperTriangular) {w : n → R} {j : n}
    (hw : ∀ k, j ≤ k → w k = 0) : (A *ᵥ w) j = 0 := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge k j with hkj | hjk
  · rw [hA hkj, zero_mul]
  · rw [hw k hjk, mul_zero]

/-- Evaluation at one diagonal entry, as an algebra homomorphism on the upper-triangular
subalgebra. -/
def upperTriangularDiagAlgHom (K R : Type*) [CommSemiring K] [Semiring R] [Algebra K R]
    (n : Type*) [Fintype n] [LinearOrder n] (i : n) :
    blockTriangularSubalgebra K R (id : n → n) →ₐ[K] R where
  toFun := (Matrix.entryLinearMap K R i i) ∘ₗ
    (blockTriangularSubalgebra K R (id : n → n)).val.toLinearMap
  map_one' := by simp
  map_mul' M N := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
      Subalgebra.coe_mul, Matrix.entryLinearMap_apply]
    simpa only [Pi.mul_apply, diag_apply] using
      congrFun (IsUpperTriangular.diag_mul
        (mem_blockTriangularSubalgebra.mp M.property)
        (mem_blockTriangularSubalgebra.mp N.property)) i
  map_zero' := by simp
  map_add' M N := by simp
  commutes' r := by simp [algebraMap_matrix_apply]

@[simp]
theorem upperTriangularDiagAlgHom_apply (K R : Type*) [CommSemiring K] [Semiring R]
    [Algebra K R] (n : Type*) [Fintype n] [LinearOrder n] (i : n)
    (M : blockTriangularSubalgebra K R (id : n → n)) :
    upperTriangularDiagAlgHom K R n i M = M.val i i :=
  by simp [upperTriangularDiagAlgHom]

/-- An entry of a product of lower- and upper-triangular matrices only involves the indices
`k ≤ min i j`. -/
theorem mul_apply_eq_sum_Iic_of_isLowerTriangular_of_isUpperTriangular
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
    {L U : Matrix ι ι R} (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (i j : ι) :
    (L * U) i j = ∑ k ∈ Finset.Iic (min i j), L i k * U k j := by
  rw [Matrix.mul_apply]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  rcases min_lt_iff.mp (not_le.mp (Finset.mem_Iic.not.mp hk)) with h | h
  · rw [hL h, zero_mul]
  · rw [hU h, mul_zero]

/-- An entry of `L * Lᵀ` for lower-triangular `L` only involves the columns `k ≤ min i j`. -/
theorem IsLowerTriangular.mul_transpose_apply_eq_sum_Iic
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
    {L : Matrix ι ι R} (hL : L.IsLowerTriangular) (i j : ι) :
    (L * Lᵀ) i j = ∑ k ∈ Finset.Iic (min i j), L i k * L j k := by
  apply mul_apply_eq_sum_Iic_of_isLowerTriangular_of_isUpperTriangular hL
  exact fun _ _ h ↦ hL h

/-- **Rows of a lower-triangular matrix in a lower set of indices see only the columns in it.**
Restricting the rows of `L * U` to a lower set of indices, the range of an injective `e`, gives the
principal submatrix of `L` on that set times the corresponding rows of `U`, whatever `U` is. For
`U = Lᵀ` and `e = Fin.castLE`, the leading principal submatrix of a lower-triangular Gram matrix is
the Gram matrix of the leading principal submatrix. -/
theorem IsLowerTriangular.submatrix_mul {ι κ μ ν : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]
    {L : Matrix ι ι R} (hL : L.IsLowerTriangular) (U : Matrix ι ν R) {e : κ → ι}
    (he : Function.Injective e) (hlow : IsLowerSet (Set.range e)) (f : μ → ν) :
    (L * U).submatrix e f = L.submatrix e e * U.submatrix e f :=
  -- an index `k` with `L (e i) k ≠ 0` lies below `e i`, hence in the lower set
  submatrix_mul_of_injective L U e e f he fun i _ hk ↦
    hlow (le_of_not_gt fun h ↦ hk (hL h)) ⟨i, rfl⟩

/-- **Columns of a lower-triangular matrix in an upper set of indices see only the rows in it.**
Restricting the columns of `U * L` to an upper set of indices, the range of an injective `e`,
gives the corresponding columns of `U` times the principal submatrix of `L` on that set, whatever
`U` is. This is the column counterpart of `Matrix.IsLowerTriangular.submatrix_mul`. -/
theorem IsLowerTriangular.submatrix_mul_of_isUpperSet {ι κ μ ν : Type*} [LinearOrder ι]
    [Fintype ι] [Fintype κ] {L : Matrix ι ι R} (hL : L.IsLowerTriangular) (U : Matrix ν ι R)
    {e : κ → ι} (he : Function.Injective e) (hup : IsUpperSet (Set.range e)) (f : μ → ν) :
    (U * L).submatrix f e = U.submatrix f e * L.submatrix e e :=
  -- an index `j` with `L j (e k) ≠ 0` lies above `e k`, hence in the upper set
  submatrix_mul_of_injective_right U L f e e he fun _ k hj ↦
    hup (le_of_not_gt fun h ↦ hj (hL h)) ⟨k, rfl⟩

/-- A lower-triangular matrix over a linearly ordered semiring with nonnegative diagonal whose
product with its transpose is the identity is itself the identity. -/
theorem IsLowerTriangular.eq_one_of_mul_transpose_self_eq_one
    {K : Type*} [Semiring K] [LinearOrder K] [IsOrderedRing K]
    {Q : Matrix n n K} (hQ : Q.IsLowerTriangular) (hQnonneg : ∀ i, 0 ≤ Q i i)
    (hQorth : Q * Qᵀ = 1) : Q = 1 := by
  -- Column by column from the left: once the earlier columns are known to be those of the
  -- identity, `(Q * Qᵀ) i j = Q i j * Q j j`, so `Q j j` is a nonnegative square root of `1` and
  -- the other entries of the column vanish.
  ext i j
  induction j using WellFoundedLT.induction generalizing i with
  | _ j ih =>
    have hcol (i : n) : (Q * Qᵀ) i j = Q i j * Q j j := by
      simp only [Matrix.mul_apply, transpose_apply]
      refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (by simp)
      rcases hkj.lt_or_gt with h | h
      · rw [ih k h j, one_apply_ne h.ne', mul_zero]
      · rw [hQ h, mul_zero]
    have hjj : Q j j = 1 :=
      TauCeti.eq_one_of_nonneg_of_mul_self_eq_one (hQnonneg j)
        (by rw [← hcol, hQorth, one_apply_eq])
    obtain rfl | hij := eq_or_ne i j
    · rw [one_apply_eq, hjj]
    · have h := hcol i
      rw [hQorth, one_apply_ne hij, hjj, mul_one] at h
      rw [one_apply_ne hij, h]

/-- Lower-triangular matrices over an ordered field with positive diagonal are determined by
their Gram matrices `L * Lᵀ`.

Equivalently, the map `L ↦ L * Lᵀ` is injective on positive-diagonal lower-triangular matrices.
The empty index type is included. -/
theorem IsLowerTriangular.eq_of_mul_transpose_self_eq
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {L M : Matrix n n K} (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular)
    (hLpos : ∀ i, 0 < L i i) (hMpos : ∀ i, 0 < M i i)
    (hgram : L * Lᵀ = M * Mᵀ) : L = M := by
  have hLdet : IsUnit L.det := by
    rw [det_of_isLowerTriangular L hL, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hLpos i).ne'
  let _ : Invertible L := invertibleOfIsUnitDet L hLdet
  have hLinv : L⁻¹.IsLowerTriangular :=
    blockTriangular_inv_of_blockTriangular hL
  have hQtri : (L⁻¹ * M).IsLowerTriangular := hLinv.mul hM
  have hQdiag : ∀ i, 0 < (L⁻¹ * M) i i := by
    intro i
    have hdiag := congrFun (hLinv.diag_mul hM) i
    simp only [Pi.mul_apply, diag_apply] at hdiag
    rw [hdiag]
    apply mul_pos
    · have hinvdiag : L⁻¹ i i * L i i = 1 := by
        simpa only [Pi.mul_apply, Pi.one_apply, diag_apply] using
          congrFun (BlockTriangular.diag_inv_mul_diag OrderDual.toDual.injective hL hLdet) i
      nlinarith [hLpos i]
    · exact hMpos i
  have hQorth := inv_mul_mul_transpose_inv_mul_eq_one hLdet hgram
  have hQone : L⁻¹ * M = 1 := by
    exact hQtri.eq_one_of_mul_transpose_self_eq_one (fun i ↦ (hQdiag i).le) hQorth
  calc
    L = L * 1 := (Matrix.mul_one L).symm
    _ = L * (L⁻¹ * M) := by rw [hQone]
    _ = M := by rw [← Matrix.mul_assoc, mul_nonsing_inv L hLdet, Matrix.one_mul]

section IntervalRestriction

variable {ι κ R : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]

/-- Restricting upper-triangular matrices to an order-connected set of indices preserves
multiplication. -/
theorem IsUpperTriangular.submatrix_mul [NonUnitalNonAssocSemiring R] {A B : Matrix ι ι R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    (e : κ ↪ ι) (he : Set.OrdConnected (Set.range e)) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun _ ↦ rfl)
  intro k hk
  by_cases hki : k < e i
  · simp [hA hki]
  by_cases hjk : e j < k
  · simp [hB hjk]
  exact False.elim (hk (he.out ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨not_lt.mp hki, not_lt.mp hjk⟩))

/-- Restricting an upper-triangular matrix to an order-connected set of indices preserves
powers. -/
theorem IsUpperTriangular.submatrix_pow [Semiring R] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι R} (hA : A.IsUpperTriangular)
    (e : κ ↪ ι) (he : Set.OrdConnected (Set.range e)) (n : ℕ) :
    (A ^ n).submatrix e e = (A.submatrix e e) ^ n := by
  induction n with
  | zero => simp only [pow_zero, submatrix_one_embedding]
  | succ n ih => rw [pow_succ, IsUpperTriangular.submatrix_mul (hA.pow n) hA e he, ih, pow_succ]

end IntervalRestriction

/-- The diagonal of a power of an upper-triangular matrix is the corresponding power of the
diagonal entry. -/
@[simp]
theorem pow_apply_diag_of_isUpperTriangular {T : Type*} [Semiring T] {M : Matrix n n T}
    (hM : M.IsUpperTriangular) (k : ℕ) (i : n) : (M ^ k) i i = M i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hdiag := congrFun (IsUpperTriangular.diag_mul (hM.pow k) hM) i
      simp only [Pi.mul_apply, diag_apply] at hdiag
      rw [pow_succ, hdiag, ih, ← pow_succ]

/-- **A geometric series in a strictly upper-triangular matrix is upper unitriangular**, for any
truncation `k` that is positive whenever the index type is inhabited.

Over an empty index type both conditions are vacuous, so nothing is asked of `k` there. -/
theorem isUpperUnitriangular_geom_sum_of_isUpperTriangular_of_diag_eq_zero
    {T : Type*} [Semiring T] {M : Matrix n n T} (hM : M.IsUpperTriangular)
    (hdiag : ∀ i, M i i = 0) {k : ℕ} (hk : Nonempty n → 0 < k) :
    (∑ j ∈ Finset.range k, M ^ j).IsUpperUnitriangular := by
  -- below the diagonal every power vanishes; on the diagonal every power after the zeroth does,
  -- leaving the `1` that `M ^ 0` contributes -- and the index `i` is itself the inhabitant that
  -- makes the range nonempty
  rw [isUpperUnitriangular_def]
  refine ⟨?_, ?_⟩
  · intro i j hji
    simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun l _ ↦ (hM.pow l) hji
  · intro i
    simp only [Matrix.sum_apply, pow_apply_diag_of_isUpperTriangular hM, hdiag i]
    simp [zero_pow_eq, hk ⟨i⟩]

/-- **The geometric series in a strictly upper-triangular matrix, truncated at the size of the
matrix, is upper unitriangular.**

This is the truncation that appears when inverting `1 - M`, being the exponent at which `M` has
already died (`Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero`). -/
theorem isUpperUnitriangular_geom_sum_card_of_isUpperTriangular_of_diag_eq_zero
    {T : Type*} [Semiring T] {M : Matrix n n T} (hM : M.IsUpperTriangular)
    (hdiag : ∀ i, M i i = 0) :
    (∑ j ∈ Finset.range (Fintype.card n), M ^ j).IsUpperUnitriangular :=
  isUpperUnitriangular_geom_sum_of_isUpperTriangular_of_diag_eq_zero hM hdiag
    fun _ ↦ Fintype.card_pos

variable {S : Type*} [CommRing S] {M : Matrix n n S}

/-- On the diagonal, the inverse of an invertible upper-triangular matrix inverts entrywise:
`M⁻¹ i i * M i i = 1`. -/
theorem inv_apply_diag_mul_of_isUpperTriangular [Invertible M] (hM : M.IsUpperTriangular)
    (i : n) : M⁻¹ i i * M i i = 1 := by
  simpa only [Pi.mul_apply, Pi.one_apply, diag_apply] using
    congrFun (BlockTriangular.diag_inv_mul_diag Function.injective_id hM
      (isUnit_det_of_invertible M)) i

/-- Where an invertible upper-triangular matrix has a `1` on the diagonal, so does its inverse.
The hypothesis is needed only at the entry asked about. -/
theorem inv_apply_diag_of_isUpperTriangular [Invertible M] (hM : M.IsUpperTriangular) {i : n}
    (hdiag : M i i = 1) : M⁻¹ i i = 1 := by
  simpa [hdiag] using inv_apply_diag_mul_of_isUpperTriangular hM i

/-- On the diagonal, the inverse of an invertible lower-triangular matrix inverts entrywise:
`M⁻¹ i i * M i i = 1`. -/
theorem inv_apply_diag_mul_of_isLowerTriangular [Invertible M] (hM : M.IsLowerTriangular)
    (i : n) : M⁻¹ i i * M i i = 1 := by
  simpa only [Pi.mul_apply, Pi.one_apply, diag_apply] using
    congrFun (BlockTriangular.diag_inv_mul_diag OrderDual.toDual.injective hM
      (isUnit_det_of_invertible M)) i

/-- Where an invertible lower-triangular matrix has a `1` on the diagonal, so does its inverse.
The hypothesis is needed only at the entry asked about. -/
theorem inv_apply_diag_of_isLowerTriangular [Invertible M] (hM : M.IsLowerTriangular) {i : n}
    (hdiag : M i i = 1) : M⁻¹ i i = 1 := by
  simpa [hdiag] using inv_apply_diag_mul_of_isLowerTriangular hM i

/-- **Inverse of a principal block of a lower-triangular matrix on an interval.** On an
order-connected set of indices, the range of an injective `e`, the principal submatrix of the
inverse of an invertible lower-triangular matrix is the inverse of its principal submatrix. -/
theorem IsLowerTriangular.inv_submatrix_of_ordConnected {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hM : M.IsLowerTriangular) (hdet : IsUnit M.det) {e : κ → n} (he : Function.Injective e)
    (hS : (Set.range e).OrdConnected) : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have : Invertible M := M.invertibleOfIsUnitDet hdet
  have hinv : M⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hM
  -- lower triangular over `n` is upper triangular over `nᵒᵈ`, where interval restriction
  -- preserves products
  refine inv_eq_right_inv
    ((IsUpperTriangular.submatrix_mul (ι := nᵒᵈ) hM hinv ⟨e, he⟩ hS.dual).symm.trans ?_)
  exact (congrArg (·.submatrix e e) (mul_nonsing_inv M hdet)).trans (submatrix_one e he)

/-- **Trailing blocks of the inverse of `L Lᵀ`.** For an invertible lower-triangular `L` and an
upper set of indices, the range of an injective `e`, the principal submatrix of `(L Lᵀ)⁻¹` on that
set is `(L_{ee} L_{ee}ᵀ)⁻¹`. Read for a Gaussian vector with precision `L Lᵀ`: its trailing
coordinates have precision `L_{ee} L_{ee}ᵀ`. -/
theorem IsLowerTriangular.submatrix_inv_mul_transpose_of_isUpperSet {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hM : M.IsLowerTriangular) (hdet : IsUnit M.det) {e : κ → n}
    (he : Function.Injective e) (hup : IsUpperSet (Set.range e)) :
    (M * Mᵀ)⁻¹.submatrix e e = (M.submatrix e e * (M.submatrix e e)ᵀ)⁻¹ := by
  have : Invertible M := M.invertibleOfIsUnitDet hdet
  have hinv : M⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hM
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← transpose_nonsing_inv,
    hinv.submatrix_mul_of_isUpperSet _ he hup e, ← transpose_submatrix,
    hM.inv_submatrix_of_ordConnected hdet he hup.ordConnected]

/-- A product of upper-unitriangular matrices is upper unitriangular. -/
theorem IsUpperUnitriangular.mul {T p : Type*} [NonAssocSemiring T] [Fintype p]
    [LinearOrder p] {M N : Matrix p p T} (hM : M.IsUpperUnitriangular)
    (hN : N.IsUpperUnitriangular) : (M * N).IsUpperUnitriangular := by
  refine ⟨hM.1.mul hN.1, fun i ↦ ?_⟩
  have hdiag := congrFun (hM.1.diag_mul hN.1) i
  simp only [Pi.mul_apply, diag_apply] at hdiag
  rw [hdiag, hM.2 i, hN.2 i, one_mul]

/-- An entry strictly above the diagonal of a product of upper-unitriangular matrices is the sum
of the two entries and of the products through the intermediate indices:
`(M * N) i j = M i j + N i j + ∑_{i < k < j} M i k * N k j`. -/
theorem IsUpperUnitriangular.mul_apply_of_lt {T p : Type*} [NonAssocSemiring T] [Fintype p]
    [LinearOrder p] [LocallyFiniteOrder p] {M N : Matrix p p T} (hM : M.IsUpperUnitriangular)
    (hN : N.IsUpperUnitriangular) {i j : p} (hij : i < j) :
    (M * N) i j = M i j + N i j + ∑ k ∈ Finset.Ioo i j, M i k * N k j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i j))]
  · rw [Finset.Icc_eq_cons_Ioc hij.le, Finset.sum_cons, Finset.Ioc_eq_cons_Ioo hij,
      Finset.sum_cons, hM.apply_diag, hN.apply_diag, one_mul, mul_one]
    abel
  · intro k _ hk
    rcases lt_trichotomy k i with hki | rfl | hik
    · rw [hM.isUpperTriangular hki, zero_mul]
    · exact absurd (Finset.left_mem_Icc.2 hij.le) hk
    · have hjk : j < k := lt_of_not_ge fun hkj ↦ hk (Finset.mem_Icc.2 ⟨hik.le, hkj⟩)
      rw [hN.isUpperTriangular hjk, mul_zero]

/-- Multiplying on the left by an upper-unitriangular matrix does not change the entry `(i, j)` of
a matrix whose column `j` vanishes strictly below row `i`: `(M * N) i j = N i j`. -/
theorem IsUpperUnitriangular.mul_apply_of_forall_lt_eq_zero {T p : Type*} [NonAssocSemiring T]
    [Fintype p] [LinearOrder p] {M : Matrix p p T} (hM : M.IsUpperUnitriangular)
    (N : Matrix p p T) {i j : p} (hN : ∀ a, i < a → N a j = 0) : (M * N) i j = N i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hM.apply_diag, one_mul]
  · intro a _ hai
    rcases hai.lt_or_gt with hai | hia
    · rw [hM.isUpperTriangular hai, zero_mul]
    · rw [hN a hia, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Multiplying a matrix unit `c Eᵢⱼ` on the left by an upper-unitriangular matrix leaves it
unchanged when its row `i` is the least index: the `i`-th column of the factor is that of the
identity. -/
theorem IsUpperUnitriangular.mul_single_of_isBot {T p : Type*} [NonAssocSemiring T] [Fintype p]
    [DecidableEq p] [PartialOrder p] {G : Matrix p p T} (hG : G.IsUpperUnitriangular) {i : p}
    (hi : IsBot i) (j : p) (c : T) : G * single i j c = single i j c := by
  ext a b
  obtain rfl | hb := eq_or_ne b j
  · rw [mul_single_apply_same]
    obtain rfl | ha := eq_or_ne a i
    · rw [hG.apply_diag, one_mul, single_apply_same]
    · rw [hG.isUpperTriangular ((hi a).lt_of_ne ha.symm), zero_mul,
        single_apply_of_row_ne ha.symm]
  · rw [mul_single_apply_of_ne (hbj := hb), single_apply_of_col_ne _ _ hb.symm]

/-- Multiplying a matrix unit `c Eᵢⱼ` on the right by an upper-unitriangular matrix leaves it
unchanged when its column `j` is the greatest index: the `j`-th row of the factor is that of the
identity. -/
theorem IsUpperUnitriangular.single_mul_of_isTop {T p : Type*} [NonAssocSemiring T] [Fintype p]
    [DecidableEq p] [PartialOrder p] {G : Matrix p p T} (hG : G.IsUpperUnitriangular) {j : p}
    (hj : IsTop j) (i : p) (c : T) : single i j c * G = single i j c := by
  ext a b
  obtain rfl | ha := eq_or_ne a i
  · rw [single_mul_apply_same]
    obtain rfl | hb := eq_or_ne b j
    · rw [hG.apply_diag, mul_one, single_apply_same]
    · rw [hG.isUpperTriangular ((hj b).lt_of_ne hb), mul_zero, single_apply_of_col_ne _ _ hb.symm]
  · rw [single_mul_apply_of_ne (h := ha), single_apply_of_row_ne ha.symm]

/-- An upper-unitriangular matrix whose entries above the diagonal vanish away from one
off-diagonal position `(i, j)` is `1 + t Eᵢⱼ`, with `t` its entry there. -/
theorem IsUpperUnitriangular.eq_one_add_single {T p : Type*} [AddZeroClass T] [One T]
    [DecidableEq p] [LinearOrder p] {Z : Matrix p p T} (hZ : Z.IsUpperUnitriangular) {i j : p}
    (hij : i ≠ j) (hz : ∀ a b : p, a < b → ¬ (a = i ∧ b = j) → Z a b = 0) :
    Z = 1 + single i j (Z i j) := by
  ext a b
  by_cases hab : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := hab
    rw [Matrix.add_apply, single_apply_same, one_apply_ne hij, zero_add]
  · rw [Matrix.add_apply, single_apply_of_ne (h := fun h : i = a ∧ j = b ↦
      hab ⟨h.1.symm, h.2.symm⟩), add_zero]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [hz a b h hab, one_apply_ne h.ne]
    · rw [hZ.apply_diag, one_apply_eq]
    · rw [hZ.isUpperTriangular h, one_apply_ne h.ne']

/-- Every natural power of an upper-unitriangular matrix is upper unitriangular. -/
theorem IsUpperUnitriangular.pow {T p : Type*} [Semiring T] [Fintype p] [LinearOrder p]
    {M : Matrix p p T} (hM : M.IsUpperUnitriangular) (k : ℕ) :
    (M ^ k).IsUpperUnitriangular := by
  induction k with
  | zero => exact isUpperUnitriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul hM

/-- The inverse of an upper-unitriangular matrix is upper unitriangular. -/
theorem IsUpperUnitriangular.inv {T p : Type*} [CommRing T] [Fintype p] [LinearOrder p]
    {M : Matrix p p T} (hM : M.IsUpperUnitriangular) :
    M⁻¹.IsUpperUnitriangular := by
  -- The determinant is `1`, so `M` is invertible.
  have := ((isUnit_iff_isUnit_det M).2 hM.isUnit_det).invertible
  refine ⟨blockTriangular_inv_of_blockTriangular hM.1, fun i ↦ ?_⟩
  exact inv_apply_diag_of_isUpperTriangular hM.1 (hM.2 i)

/-- Subtracting the identity from an upper-unitriangular matrix gives a nilpotent matrix. -/
theorem IsUpperUnitriangular.isNilpotent_sub_one {T p : Type*} [Ring T] [Fintype p]
    [LinearOrder p] {M : Matrix p p T} (hM : M.IsUpperUnitriangular) :
    _root_.IsNilpotent (M - 1) :=
  isNilpotent_of_isUpperTriangular_of_diag_eq_zero
    hM.isUpperTriangular_sub_one hM.sub_one_apply_diag

/-- A nonzero submodule invariant under strictly upper-triangular matrices contains a nonzero
vector annihilated by all of them. Neither a field nor commutation of the matrices is required. -/
theorem exists_ne_zero_forall_mulVec_eq_zero_of_invariant_submodule
    {S ι κ : Type*} [Semiring S] [Fintype ι] [LinearOrder ι]
    (A : κ → Matrix ι ι S) (htri : ∀ j, (A j).IsUpperTriangular)
    (hdiag : ∀ j a, A j a a = 0) (N : Submodule S (ι → S)) (hN : N ≠ ⊥)
    (hstable : ∀ j v, v ∈ N → A j *ᵥ v ∈ N) :
    ∃ v ∈ N, v ≠ 0 ∧ ∀ j, A j *ᵥ v = 0 := by
  classical
  let P : ι → Prop := fun a ↦ ∃ v ∈ N, v a ≠ 0 ∧ ∀ b, a < b → v b = 0
  have hP : ∃ a, P a := by
    obtain ⟨v, hv, hv0⟩ := N.ne_bot_iff.mp hN
    obtain ⟨a, ha, htop⟩ := TauCeti.exists_ne_zero_forall_gt_eq_zero v hv0
    exact ⟨a, v, hv, ha, htop⟩
  obtain ⟨a, ha, hmin⟩ := (Set.toFinite {a | P a}).exists_minimal hP
  obtain ⟨v, hv, hva, hsupport⟩ := ha
  refine ⟨v, hv, fun h ↦ hva (congrFun h a), fun j ↦ ?_⟩
  by_contra hzero
  obtain ⟨b, hb, htop'⟩ := TauCeti.exists_ne_zero_forall_gt_eq_zero (A j *ᵥ v) hzero
  have hvanish (c : ι) (hac : a ≤ c) : (A j *ᵥ v) c = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    by_cases hcd : d ≤ c
    · have hentry : A j c d = 0 := by
        obtain hdc | rfl := hcd.lt_or_eq
        · exact htri j hdc
        · exact hdiag j d
      exact mul_eq_zero_of_left hentry _
    · exact mul_eq_zero_of_right _ (hsupport d (hac.trans_lt (lt_of_not_ge hcd)))
  have hba : b < a := lt_of_not_ge fun hab ↦ hb (hvanish b hab)
  exact hba.not_ge (hmin ⟨A j *ᵥ v, hstable j v hv, hb, htop'⟩ hba.le)

/-- Replacing the column `a` of both factors of a product leaves every earlier column `c < a` of
the product unchanged, when the right factor is upper triangular. -/
theorem updateCol_mul_updateCol_apply_of_lt {T l p : Type*} [NonUnitalNonAssocSemiring T]
    [Fintype p] [DecidableEq p] [Preorder p] {J : Matrix l p T} {H : Matrix p p T}
    (hH : H.IsUpperTriangular) {a c : p} (hca : c < a) (x : l → T) (y : p → T) (i : l) :
    (J.updateCol a x * H.updateCol a y) i c = (J * H) i c := by
  simp only [Matrix.mul_apply, updateCol_apply, hca.ne, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [hk, hH hca, mul_zero, mul_zero]
  · rfl

/-- A unitriangular system on a set `S` of rows not containing `a`: there is a vector `y`, equal to
`1` at `a` and supported on `S ∪ {a}`, whose product with the principal submatrix of `J` on `S` is
`u`. -/
theorem exists_sum_mul_eq_of_isUpperUnitriangular {ι T : Type*} [LinearOrder ι] [Ring T]
    {J : Matrix ι ι T} (hJ : J.IsUpperUnitriangular) (u : ι → T) (a : ι) (S : Finset ι)
    (haS : a ∉ S) :
    ∃ y : ι → T, y a = 1 ∧ (∀ l, l ∉ S → l ≠ a → y l = 0) ∧
      ∀ i ∈ S, ∑ l ∈ S, J i l * y l = u i := by
  -- On `S` the vector `y` solves a unitriangular system, a principal submatrix of `J`.
  let M : Matrix S S T := J.submatrix (↑) (↑)
  have hM : M.IsUpperUnitriangular := hJ.submatrix (Subtype.val_strictMono _)
  -- The two `DecidableEq` instances on `S`, from `ι` and from the order of `S`, agree.
  have hN : IsNilpotent (M - 1) := by convert hM.isNilpotent_sub_one
  have hunit : IsUnit M := by simpa using hN.isUnit_one_add
  obtain ⟨M', hM'⟩ := hunit.exists_right_inv
  let z : S → T := M' *ᵥ fun t : S ↦ u t
  have hz : M *ᵥ z = fun t : S ↦ u t := by
    simp only [z, mulVec_mulVec, hM', one_mulVec]
  let y : ι → T := fun l ↦ if h : l ∈ S then z ⟨l, h⟩ else if l = a then 1 else 0
  refine ⟨y, by simp [y, haS], fun l hl hla ↦ by simp [y, hl, hla], fun i hi ↦ ?_⟩
  have := congrFun hz ⟨i, hi⟩
  simp only [M, mulVec, dotProduct, submatrix_apply] at this
  rw [← this, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [y, t.property]

end Matrix

open scoped Matrix

namespace TauCeti

/-- A transvection whose off-diagonal entry lies strictly *below* the diagonal is upper
triangular exactly when its parameter vanishes. The complementary case, an entry on or above the
diagonal, is Mathlib's `Matrix.blockTriangular_transvection`. -/
@[simp]
theorem isUpperTriangular_transvection_iff {n : Type*} [DecidableEq n] [Preorder n]
    {A : Type*} [CommRing A] {i j : n} (hij : j < i) (c : A) :
    (Matrix.transvection i j c).IsUpperTriangular ↔ c = 0 := by
  refine ⟨fun h => ?_, fun hc => ?_⟩
  · have hentry := h hij
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hij.ne',
      Matrix.single_apply_same, zero_add] at hentry
    exact hentry
  · rw [hc, Matrix.transvection_zero]
    exact Matrix.blockTriangular_one

/-- **A triangular selection of coordinates makes the rows independent.** If some choice `e` of a
coordinate for each row makes the matrix upper triangular - `M i (e j) = 0` for `j < i` - with a
nonzero diagonal, then the rows are independent over any ring without zero divisors. -/
theorem vecMul_injective_of_submatrix_isUpperTriangular {K ι κ : Type*} [Ring K]
    [NoZeroDivisors K] [Fintype ι] [LinearOrder ι] {M : Matrix ι κ K}
    (e : ι → κ) (hlt : ∀ i j, j < i → M i (e j) = 0) (hdiag : ∀ i, M i (e i) ≠ 0) :
    Function.Injective M.vecMul := by
  intro x y hxy
  have hv : (x - y) ᵥ* M = 0 := by rw [Matrix.sub_vecMul, sub_eq_zero]; exact hxy
  suffices ∀ j, (x - y) j = 0 from sub_eq_zero.1 (funext this)
  -- Back-substitution: in the vanishing combination `(x - y) ᵥ* M` of the rows, the coordinate
  -- `e j` isolates the coefficient of row `j` once those of the earlier rows are known to vanish.
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    have hj := congrFun hv (e j)
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply,
      Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)] at hj
    · exact (mul_eq_zero.1 hj).resolve_right (hdiag j)
    · rcases hij.lt_or_gt with h | h
      · rw [ih i h, zero_mul]
      · rw [hlt i j h, mul_zero]

/-! ### Unit-diagonal matrices with prescribed entries -/

section UnitDiagonalMatrixOfEntries

variable {ι R : Type*} [Zero R] [One R]

open Classical in
/-- The matrix with the entry `1` on the diagonal, the prescribed entry `f p` at each
off-diagonal pair `p` with `P p`, and the entry `0` everywhere else. When `P` holds only for
pairs `i < j` it is upper unitriangular
(`TauCeti.isUpperUnitriangular_unitDiagonalMatrixOfEntries`). -/
noncomputable def unitDiagonalMatrixOfEntries (P : ι × ι → Prop)
    (f : {p : ι × ι // P p} → R) : Matrix ι ι R :=
  Matrix.of fun i j => if i = j then 1 else if h : P (i, j) then f ⟨(i, j), h⟩ else 0

/-- Evaluate an entry of the unit-diagonal matrix assembled from `f`. -/
theorem unitDiagonalMatrixOfEntries_apply [DecidableEq ι] (P : ι × ι → Prop) [DecidablePred P]
    (f : {p : ι × ι // P p} → R) (i j : ι) :
    unitDiagonalMatrixOfEntries P f i j = if i = j then 1 else if h : P (i, j) then
      f ⟨(i, j), h⟩ else 0 := by
  simp only [unitDiagonalMatrixOfEntries, Matrix.of_apply]
  -- Splitting on the predicates selects the same branches for classical and supplied decidability.
  split_ifs <;> rfl

/-- The entry of `unitDiagonalMatrixOfEntries P f` at a pair satisfying `P`, off the
diagonal, is the prescribed one. -/
@[simp]
theorem unitDiagonalMatrixOfEntries_apply_of_mem (P : ι × ι → Prop)
    (f : {p : ι × ι // P p} → R) {i j : ι} (hij : i ≠ j) (h : P (i, j)) :
    unitDiagonalMatrixOfEntries P f i j = f ⟨(i, j), h⟩ := by
  simp only [unitDiagonalMatrixOfEntries, Matrix.of_apply, ite_eq_right hij, dite_eq_left h]

/-- Every diagonal entry of `unitDiagonalMatrixOfEntries P f` is one. -/
@[simp]
theorem unitDiagonalMatrixOfEntries_apply_self (P : ι × ι → Prop)
    (f : {p : ι × ι // P p} → R) (i : ι) :
    unitDiagonalMatrixOfEntries P f i i = 1 := by
  simp only [unitDiagonalMatrixOfEntries, Matrix.of_apply, ite_true]

/-- The entries of `unitDiagonalMatrixOfEntries P f` off the diagonal and off the pairs
satisfying `P` are zero. -/
@[simp]
theorem unitDiagonalMatrixOfEntries_apply_of_notMem (P : ι × ι → Prop)
    (f : {p : ι × ι // P p} → R) {i j : ι} (hij : i ≠ j) (h : ¬ P (i, j)) :
    unitDiagonalMatrixOfEntries P f i j = 0 := by
  simp only [unitDiagonalMatrixOfEntries, Matrix.of_apply, ite_eq_right hij, dite_eq_right h]

/-- If every pair satisfying `P` lies strictly above the diagonal,
`unitDiagonalMatrixOfEntries P f` is upper unitriangular. -/
theorem isUpperUnitriangular_unitDiagonalMatrixOfEntries [Preorder ι] (P : ι × ι → Prop)
    (hP : ∀ p, P p → p.1 < p.2) (f : {p : ι × ι // P p} → R) :
    (unitDiagonalMatrixOfEntries P f).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  exact ⟨fun i j hji => unitDiagonalMatrixOfEntries_apply_of_notMem P f (ne_of_lt hji).symm
      (fun h' => lt_irrefl j (hji.trans (hP (i, j) h'))),
    unitDiagonalMatrixOfEntries_apply_self P f⟩

end UnitDiagonalMatrixOfEntries

end TauCeti

namespace Matrix

open Classical in
/-- Subtracting from each row of `G` a combination of the rows below it is multiplication on the
left by an upper-unitriangular matrix. -/
theorem exists_isUpperUnitriangular_mul_apply {R m n : Type*} [Ring R] [Fintype m] [Preorder m]
    (G : Matrix m n R) {w : m → n → R}
    (hw : ∀ i, w i ∈ Submodule.span R (G.row '' ↑(Finset.univ.filter fun j ↦ i < j))) :
    ∃ U : Matrix m m R, U.IsUpperUnitriangular ∧ ∀ i l, (U * G) i l = G i l - w i l := by
  classical
  choose c hc using fun i ↦ (Submodule.mem_span_image_finset_iff_exists_fun' R).mp (hw i)
  let U := TauCeti.unitDiagonalMatrixOfEntries (fun p : m × m ↦ p.1 < p.2)
    (fun p ↦ -c p.val.1 p.val.2)
  refine ⟨U, TauCeti.isUpperUnitriangular_unitDiagonalMatrixOfEntries _ (fun _ h ↦ h) _,
    fun i l ↦ ?_⟩
  have hterm (j : m) : U i j * G j l =
      (if i = j then G j l else 0) - (if i < j then c i j * G j l else 0) := by
    by_cases hij : i = j
    · subst j
      simp [U, TauCeti.unitDiagonalMatrixOfEntries_apply_self]
    · by_cases hlt : i < j
      · simp [U, TauCeti.unitDiagonalMatrixOfEntries_apply_of_mem, hij, hlt]
      · simp [U, TauCeti.unitDiagonalMatrixOfEntries_apply_of_notMem, hij, hlt]
  rw [← hc i]
  simp [Matrix.mul_apply, hterm, Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_apply]

/-- A matrix is lower triangular exactly when its entries above the diagonal vanish. -/
theorem isLowerTriangular_iff {R m : Type*} [Zero R] [LT m] {B : Matrix m m R} :
    B.IsLowerTriangular ↔ ∀ i j, i < j → B i j = 0 :=
  Iff.rfl

/-- A lower-triangular matrix whose diagonal entries are one has determinant one. -/
theorem IsLowerTriangular.det_eq_one {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [LinearOrder m] {B : Matrix m m R} (hB : B.IsLowerTriangular) (hdiag : ∀ i, B i i = 1) :
    B.det = 1 := by
  rw [← det_transpose]
  exact IsUpperUnitriangular.det_eq_one ⟨hB.transpose, hdiag⟩

open Finset in
/-- **Forward substitution bound.** If `B` is lower triangular with unit diagonal and entries
below the diagonal of absolute value at most `1`, then
`|(B⁻¹)ₙᵢ| ≤ δₙᵢ + ∑_{k < n} |(B⁻¹)ₖᵢ|`. -/
theorem abs_inv_apply_le_add_sum_of_isLowerTriangular {α : Type*} [CommRing α] [LinearOrder α]
    [IsOrderedRing α] {M : ℕ} {B : Matrix (Fin M) (Fin M) α} (hlow : B.IsLowerTriangular)
    (hdiag : ∀ i, B i i = 1) (hle : ∀ i j, j < i → |B i j| ≤ 1) (n i : Fin M) :
    |B⁻¹ n i| ≤ (if n = i then 1 else 0) +
      ∑ k ∈ Iio n, |B⁻¹ k i| := by
  have hB : IsUnit B.det := by
    rw [hlow.det_eq_one hdiag]
    exact isUnit_one
  have hzero : ∀ k ∈ univ.filter (¬· < n), k ≠ n → B n k * B⁻¹ k i = 0 := fun k hk hkn ↦ by
    have hlt : n < k := lt_of_le_of_ne (not_lt.1 (mem_filter.1 hk).2) (Ne.symm hkn)
    rw [isLowerTriangular_iff.1 hlow n k hlt, zero_mul]
  have h := congrFun (congrFun (mul_nonsing_inv B hB) n) i
  rw [Matrix.mul_apply, Matrix.one_apply, ← sum_filter_add_sum_filter_not univ (· < n),
    sum_eq_single_of_mem n (by simp) hzero, hdiag, one_mul] at h
  calc |B⁻¹ n i| ≤ |(if n = i then (1 : α) else 0)| +
        |∑ k ∈ univ.filter (· < n), B n k * B⁻¹ k i| := by
        rw [eq_sub_of_add_eq' h]
        exact abs_sub _ _
    _ ≤ _ := by
        rw [filter_gt_eq_Iio]
        refine add_le_add (by split_ifs <;> simp) ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun k hk ↦ ?_))
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hle n k (mem_Iio.1 hk))

open Finset in
/-- **Columns of the inverse of a unit lower triangular matrix.** If `B` is lower triangular
with unit diagonal and entries below the diagonal of absolute value at most `1`, then the `i`-th
column of `B⁻¹` has `ℓ¹` norm at most `2^(M−1−i)`. -/
theorem sum_abs_inv_apply_le_two_pow_of_isLowerTriangular {α : Type*} [CommRing α]
    [LinearOrder α] [IsOrderedRing α] {M : ℕ} {B : Matrix (Fin M) (Fin M) α}
    (hlow : B.IsLowerTriangular) (hdiag : ∀ i, B i i = 1) (hle : ∀ i j, j < i → |B i j| ≤ 1)
    (i : Fin M) : ∑ j, |B⁻¹ j i| ≤ 2 ^ (M - 1 - (i : ℕ)) :=
  Fin.sum_le_two_pow_of_le i fun n ↦
    abs_inv_apply_le_add_sum_of_isLowerTriangular hlow hdiag hle n i

/-- **Recursion downward in the level.** If `M` is strictly block triangular for the level `lev`,
then for any `q : S → T` some matrix `Z` over `T` agrees with `1` on and below the diagonal blocks,
and above them each entry is `q` of the same entry of `M * Z.map f`. -/
theorem StrictBlockTriangular.exists_apply_eq_ite {n α T S : Type*} [Fintype n] [DecidableEq n]
    [LinearOrder α] [Zero T] [One T] [NonUnitalNonAssocSemiring S] {lev : n → α} (f : T → S)
    (q : S → T) {M : Matrix n n S} (hM : M.StrictBlockTriangular lev) :
    ∃ Z : Matrix n n T, ∀ i k,
      Z i k = if lev k ≤ lev i then (1 : Matrix n n T) i k else q ((M * Z.map f) i k) := by
  -- Row `i` only involves the rows `l` with `lev i < lev l`; this is well founded as `n` is finite.
  have wf : WellFounded fun l i : n ↦ lev i < lev l := by
    let := Preorder.lift lev
    exact wellFounded_gt
  let step (k i : n) (Z : ∀ l, lev i < lev l → T) : T :=
    if lev k ≤ lev i then (1 : Matrix n n T) i k
    else q (∑ l, M i l * if h : lev i < lev l then f (Z l h) else 0)
  refine ⟨Matrix.of fun i k ↦ wf.fix (step k) i, fun i k ↦ ?_⟩
  have h_sum : (∑ l, M i l * if _ : lev i < lev l then f (wf.fix (step k) l) else 0) =
      (M * (Matrix.of fun i k ↦ wf.fix (step k) i).map f) i k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : lev i < lev l
    · rw [dite_eq_left h, Matrix.map_apply, Matrix.of_apply]
    · rw [dite_eq_right h, hM (not_lt.1 h), zero_mul, zero_mul]
  -- Unfold the fixed point once: its value at row `i` is `step k i`.
  rw [← h_sum, Matrix.of_apply, wf.fix_eq]

end Matrix
