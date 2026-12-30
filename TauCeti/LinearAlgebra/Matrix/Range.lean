/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.Data.Matrix.Composition
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpanningColumns

/-!
# Factoring matrices through a column range

A matrix `L'` factors as `L * G` whenever each of its columns belongs to the range of
matrix-vector multiplication by `L`. The column index type of `L'` need not be finite. Over an
`S`-algebra, if the columns of `L'` lie in the `S`-span of those of `L`, the factor `G` can be taken
over `S`; for a subalgebra `S` and `L` with a left inverse, two matrices whose columns span the
same `S`-submodule then differ by an invertible matrix over `S`. Over a field, a matrix with
independent columns has a left inverse. We also give a criterion, splitting off the top row, for
the column range of a matrix to be a given submodule.

Over an arbitrary semiring `R` (not necessarily commutative), this file also collects the basic
properties of row ranges `LinearMap.range M.vecMulLinear` and right-module column ranges
`LinearMap.range (M.mulVecBilin R Rᵐᵒᵖ)` (over `Rᵐᵒᵖ`): functoriality under entrywise ring
homomorphisms, block-diagonal decompositions, the equivalence between row ranges over `Rᵐᵒᵖ` and
column ranges over `R`, finiteness, `Matrix.submatrix`, the identity matrix
`1 : Matrix m m R`, and column-range `finrank` formulas under `StrongRankCondition Rᵐᵒᵖ`.

Over a field, a vector `v` lies in the column range of `A` exactly when it is orthogonal, for the
dot product, to every `z` with `z ᵥ* A = 0` (the Fredholm alternative): a linear functional
vanishing on the range is a dot product with such a `z`.

## Main definitions

* `Matrix.GeneralLinearGroup.equivRangeMulVecLinEq`: for `y` with injective `mulVec`, the
  bijection `a ↦ y * a` from `GL_n(K)` onto the matrices with the same column space as `y`.
* `Matrix.rangeVecMulLinearMap`, `Matrix.rangeVecMulLinearEquiv`, and
  `Matrix.rangeMulVecBilinMap`: semilinear maps and equivalences on row and column ranges induced
  by applying a ring homomorphism or ring equivalence coordinatewise.
* `Matrix.rangeVecMulLinearFromBlocksEquiv` and `Matrix.rangeMulVecBilinFromBlocksEquiv`: product
  decompositions for the row and column ranges of `Matrix.fromBlocks e 0 0 f`.
* `Matrix.rangeMulVecBilinCompEquiv`: the column range of a block matrix with entries in
  `Matrix κ κ R` is the group of `κ`-tuples in the column range of its flattening.
* `Matrix.rangeVecMulLinearTransposeMapOpEquiv`: `Rᵐᵒᵖ`-linear isomorphism identifying the row
  range of `eᵀ.map MulOpposite.op` with the column range of `e`.
* `Matrix.rangeMulVecBilinSubmatrixEquiv`: `Rᵐᵒᵖ`-linear isomorphism of column ranges when both
  rows and columns are reindexed along equivalences via `Matrix.submatrix`.
* `Matrix.rangeMulVecBilinOneEquiv` and `Matrix.rangeMulVecBilinSingleOneEquiv`: the column ranges
  of `1 : Matrix m m R` and of a diagonal matrix unit `Eᵢᵢ` are `m → Rᵐᵒᵖ` and `Rᵐᵒᵖ`.
* `Matrix.rangeMulVecBilinOfUniqueEquivSpan`: the column range of the `1 × 1` matrix
  `Matrix.uniqueRingEquiv.symm a` with entry `a` is the principal right ideal `aR`.

## Main result

* `Matrix.col_mem_range_mulVecLin`: every column of `L` lies in the range of `L.mulVecLin`.
* `Matrix.mul_eq_zero_iff_range_mulVecLin_le_ker`: `A * y = 0` iff the column range of `y` lies in
  the kernel of `A.mulVecLin`.
* `Matrix.GeneralLinearGroup.mem_range_mulVecLin_conj_iff`: conjugation transports the column range
  by the inverse change of coordinates.
* `Matrix.GeneralLinearGroup.smul_range_mulVecLin`: an invertible `g` carries the column range of
  `X` onto that of `g X`.
* `Matrix.range_mulVecLin_transpose_of_cons_cons`: the column range of the matrix with columns
  `u` and `v` is the span of `u` and `v`.
* `Matrix.row_mem_range_vecMulLinear`: every row of `e` lies in the range of `e.vecMulLinear`.
* `Matrix.col_mem_range_mulVecBilin`: every column of `M` lies in the range of
  `M.mulVecBilin R Rᵐᵒᵖ`.
* `Matrix.mem_range_vecMulLinear_fromBlocks_iff` and `Matrix.mem_range_mulVecBilin_fromBlocks_iff`:
  membership in the row and column ranges of a block-diagonal matrix.
* `Matrix.mem_range_mulVecBilin_iff_op_comp`: membership in the column range of `M` in terms of
  the row range of `Mᵀ.map op`.
* `Matrix.finite_range_mulVecBilin`: the column range of a matrix with finitely many columns is a
  finitely generated right `R`-module.
* `Matrix.finrank_range_mulVecBilin_one` and `Matrix.finrank_range_mulVecBilin_single_one`:
  column-range `finrank` of `1` and of diagonal matrix units `Eᵢᵢ` under
  `StrongRankCondition Rᵐᵒᵖ`.
* `Matrix.exists_mul_eq_of_range_le`: construct the right factor from column preimages.
* `Matrix.exists_mul_GL_eq_of_range_le`: over a field, the right factor can be taken invertible
  when the matrices have the same column index type and the matrix being factored has full
  column rank.
* `Matrix.exists_mul_map_eq_of_span_le`: if the columns of `C` lie in the `S`-span of those of
  `B`, then `C = B U` with `U` over `S`.
* `Matrix.mem_span_col_iff`, `Matrix.mem_span_col_one_iff` and
  `Matrix.GeneralLinearGroup.mem_span_col_iff_mulVec_inv_mem`: membership in the `S`-span of the
  columns of a matrix, of the identity matrix, and of an invertible matrix `w`, where it means that
  `w⁻¹ x` has entries in `S`, for a subalgebra `S`; so `w⁻¹ B` has entries in `S` when the columns
  of `B` lie in that span (`Matrix.GeneralLinearGroup.inv_mul_mem_matrix_of_col_mem_span`).
* `Matrix.coe_span_col_eq_image` and `Matrix.GeneralLinearGroup.coe_span_col_eq_preimage`: the
  `S`-span of the columns of `M` is the image of `Sⁿ` under `M`, and for invertible `w` it is the
  preimage of `Sⁿ` under `w⁻¹`.
* `Matrix.span_col_mul_map_algebraMap` and `Matrix.span_row_map_algebraMap_mul`: invertible
  changes of generators preserve column and row spans over the coefficient ring.
* `Matrix.exists_eq_mul_map_of_span_col_eq` and
  `Matrix.GeneralLinearGroup.exists_eq_mul_map_of_span_col_eq`: a left-invertible matrix is
  determined up to `GL(S)` on the right by the `S`-span of its columns.
* `Matrix.linearCombination_col_eq_mulVec`: an `S`-linear combination of the columns of a matrix
  over an `S`-algebra `A` is a matrix-vector product.
* `Submodule.span_image_algebraMap_eq_range_mulVecLin`: the `A`-span of the image of a submodule `U`
  of `m → R` is the column space over `A` of the matrix of a basis of `U`.
* `Matrix.exists_mul_eq_one_of_linearIndependent_col`,
  `Matrix.exists_mul_map_mul_eq_one_of_linearIndependent_col`: over a field, a matrix with
  independent columns has a left inverse, and so does its product with an invertible matrix over
  an algebra.
* `Submodule.exists_matrix_mul_eq_one_range_mulVecLin_eq`: over a field, every subspace `L ≤ m → K`
  admits a left-invertible basis matrix `y : Matrix m (Fin (Module.finrank K L)) K`.
* `Matrix.exists_col_mem_insert_zero_and_span_range_col_eq`: over a field, every set `S` of
  vectors in `n → K` contains the nonzero columns of a square matrix with column span `span S`.
* `Matrix.mul_left_cancel_of_mulVec_injective`, `Matrix.mul_left_cancel_iff_of_mulVec_injective`:
  cancel an injective left factor even for matrices with an empty output-column index type.
* `Matrix.mulVec_injective_of_mul_eq_one`: a matrix with a left inverse has injective `mulVec`.
* `Matrix.span_col_mul`: the `T`-span of the columns of `M * N` is the image under `M` of the
  `T`-span of the columns of `N`, for matrices over a `T`-algebra.
* `Matrix.linearIndependent_col_mul`: a left factor with injective `mulVec` keeps the linear
  independence of the columns.
* `Matrix.range_mulVecLin_eq_of_succ`: a matrix with columns in a submodule `L` of `R^(n+1)` has
  column range `L` if it reaches every vector of `L` below the top row and every vector of `L`
  supported on the top row.
* `Matrix.mem_range_mulVecLin_iff_forall_vecMul_eq_zero`: over a field, `v` is in the column range
  of `A` if and only if `z ⬝ᵥ v = 0` whenever `z ᵥ* A = 0`.
* `Matrix.mem_range_mulVecLin_transpose_iff`: over a field, the row space of `A` (the range of
  `Aᵀ`) consists of the vectors orthogonal to the kernel of `A` for the dot product.
* `Matrix.mem_range_mulVecLin_conjTranspose_iff`,
  `Matrix.ker_mulVecLin_le_iff_range_conjTranspose_le`, and
  `Matrix.ker_mulVecLin_eq_iff_range_conjTranspose_eq`: over a field with an involution, the
  range of `Aᴴ` is the sesquilinear orthogonal complement of `ker A`, so kernel inclusions and
  equalities reverse to range inclusions and equalities of conjugate transposes.
* `Matrix.forall_mulVec_mem_span_singleton_iff`: the column range of `A` lies in the line spanned
  by `y` if and only if `A` is an outer product `vecMulVec y ξ`.
* `TauCeti.mem_span_col_fromBlocks_zero_iff`, `TauCeti.mem_span_col_fromBlocks_neg_iff`: the
  spans of the columns of the block matrices `[M, 0; 0, N]` and `[X, -c; Y, c]`, the latter
  `L₁ × L₂` when `c` spans `L₁ ∩ L₂` and `X + Y` spans `L₁ + L₂`, for arbitrary column families.
* `TauCeti.exists_det_mul_det_eq_of_span_col_eq_inf_of_span_col_eq_sup`: if `c Sⁿ = w₁ Sⁿ ∩ w₂ Sⁿ`
  and `d Sⁿ = w₁ Sⁿ + w₂ Sⁿ`, then `det c · det d = det w₁ · det w₂` up to a unit of `S`.

## Attribution

`Matrix.span_col_mul` and `Matrix.linearIndependent_col_mul` are adapted from
`New.Filling.map_colLattice_finAdeleMatrix_mul` and
`New.Filling.IsLatticeOfRank.map_of_hasLeftInv` in
`src/New/Spanning/RemainingTerms/Discriminants.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean, where the matrices are over a number field and its finite adeles.
-/

public section

namespace Matrix

section LeftCancellation

variable {R m ι κ : Type*} [NonUnitalSemiring R] [Fintype ι]

/-- If matrix-vector multiplication by `L` is injective, multiplication by `L`
cancels on the left, even when the right-hand matrices have no columns. -/
theorem mul_left_cancel_of_mulVec_injective
    {L : Matrix m ι R} (hL : Function.Injective L.mulVec)
    {X Y : Matrix ι κ R} (hXY : L * X = L * Y) : X = Y := by
  classical
  rcases isEmpty_or_nonempty κ with hEmpty | hNonempty
  · ext i j
    exact (hEmpty.false j).elim
  · let : Inhabited κ := ⟨Classical.choice hNonempty⟩
    exact (mul_right_injective_iff_mulVec_injective.mpr hL) hXY

/-- If matrix-vector multiplication by `L` is injective, then `L * X = L * Y` exactly when `X = Y`,
even when the right-hand matrices have no columns. -/
theorem mul_left_cancel_iff_of_mulVec_injective
    {L : Matrix m ι R} (hL : Function.Injective L.mulVec) {X Y : Matrix ι κ R} :
    L * X = L * Y ↔ X = Y :=
  ⟨mul_left_cancel_of_mulVec_injective hL, congrArg (L * ·)⟩

/-- If `L * M = 1`, then matrix-vector multiplication by `M` is injective. -/
theorem mulVec_injective_of_mul_eq_one {R m n : Type*} [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq n] {L : Matrix n m R} {M : Matrix m n R} (h : L * M = 1) :
    Function.Injective M.mulVec :=
  Function.LeftInverse.injective (g := L.mulVec) fun v ↦ by rw [mulVec_mulVec, h, one_mulVec]

end LeftCancellation

section ColumnsOfProducts

variable {l m o : Type*} [Fintype m]

/-- The `T`-span of the columns of `M * N` is the image under `M` of the `T`-span of the columns
of `N`. -/
theorem span_col_mul {T A : Type*} [CommSemiring T] [CommSemiring A] [Algebra T A]
    (M : Matrix l m A) (N : Matrix m o A) :
    Submodule.span T (Set.range (M * N).col) =
      (Submodule.span T (Set.range N.col)).map (M.mulVecLin.restrictScalars T) := by
  -- Column `j` of `M * N` is `M` applied to column `j` of `N`.
  have h_col : M.mulVecLin.restrictScalars T ∘ N.col = (M * N).col := by
    ext j : 1
    rw [Function.comp_apply, LinearMap.restrictScalars_apply, mulVecLin_apply,
      col_mul_eq_mulVec_col]
  rw [Submodule.map_span, ← Set.range_comp, h_col]

/-- If `M.mulVec` is injective and the columns of `N` are linearly independent, then so are the
columns of `M * N`. -/
theorem linearIndependent_col_mul {R : Type*} [CommRing R] {M : Matrix l m R} {N : Matrix m o R}
    (hN : LinearIndependent R N.col) (hM : Function.Injective M.mulVec) :
    LinearIndependent R (M * N).col := by
  have h := hN.map' M.mulVecLin (LinearMap.ker_eq_bot.2 hM)
  convert h using 1
  ext j : 1
  rw [Function.comp_apply, mulVecLin_apply, col_mul_eq_mulVec_col]

end ColumnsOfProducts

variable {R m ι κ : Type*} [CommSemiring R] [Fintype ι]

/-- Every column of `L` lies in the range of matrix-vector multiplication by `L`. -/
theorem col_mem_range_mulVecLin (L : Matrix m ι R) (j : ι) :
    L.col j ∈ LinearMap.range L.mulVecLin := by
  classical
  exact ⟨Pi.single j 1, by rw [mulVecLin_apply, mulVec_single_one]⟩

/-- The product `A * y` vanishes if and only if the column span of `y` lies in the kernel of
`A.mulVecLin`. Adapted from `New.Filling.mul_eq_zero_of_colSpan_le_ker` in
`src/New/Spanning/RemainingTerms/SiegelLemma.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem mul_eq_zero_iff_range_mulVecLin_le_ker {σ : Type*} [Fintype κ]
    {A : Matrix σ ι R} {y : Matrix ι κ R} :
    A * y = 0 ↔ LinearMap.range y.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  classical
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.toLin'_apply',
    LinearEquiv.map_eq_zero_iff]

open scoped Pointwise in
/-- An invertible matrix `g` carries the column range of `X` onto the column range of `g X`. -/
@[simp]
theorem GeneralLinearGroup.smul_range_mulVecLin {R m κ : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] [Fintype κ] (g : GL m R) (X : Matrix m κ R) :
    g • LinearMap.range X.mulVecLin = LinearMap.range ((g : Matrix m m R) * X).mulVecLin := by
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists, Units.smul_def, mulVec_mulVec]

open scoped Matrix in
/-- Conjugating a matrix transports its image by the inverse change of coordinates. -/
theorem GeneralLinearGroup.mem_range_mulVecLin_conj_iff
    {K n : Type*} [CommSemiring K] [Fintype n] [DecidableEq n]
    (V : GL n K) (B : Matrix n n K) (x : n → K) :
    x ∈ LinearMap.range (V⁻¹.val * B * V.val).mulVecLin ↔
      V.val *ᵥ x ∈ LinearMap.range B.mulVecLin := by
  simp only [LinearMap.mem_range, mulVecLin_apply, ← mulVec_mulVec]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨V.val *ᵥ y, by rw [mulVec_mulVec _ V.val, V.mul_inv, one_mulVec]⟩
  · rintro ⟨y, hy⟩
    refine ⟨V⁻¹.val *ᵥ y, ?_⟩
    rw [mulVec_mulVec _ V.val, V.mul_inv, one_mulVec, hy, mulVec_mulVec, V.inv_mul, one_mulVec]

/-- The column range of the matrix with the two columns `u` and `v` is the span of `u` and `v`. -/
theorem range_mulVecLin_transpose_of_cons_cons (u v : m → R) :
    LinearMap.range (of ![u, v])ᵀ.mulVecLin = Submodule.span R {u, v} := by
  rw [range_mulVecLin, col_transpose, row_def, ← range_cons_cons_empty u v ![]]
  exact congrArg (fun f ↦ Submodule.span R (Set.range f)) (funext₂ (of_apply ![u, v]))

/-- If every column of `L'` lies in the range of `L`, then `L' = L * G` for some `G`.
The index type of the columns of `L'` need not be finite. -/
theorem exists_mul_eq_of_range_le {L : Matrix m ι R} {L' : Matrix m κ R}
    (h : ∀ j : κ, L'.col j ∈ LinearMap.range L.mulVecLin) :
    ∃ G : Matrix ι κ R, L * G = L' := by
  classical
  have hpre (j : κ) : ∃ v : ι → R, L.mulVec v = L'.col j := h j
  choose v hv using hpre
  refine ⟨Matrix.of fun i j => v j i, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hv j) i

/-- Let `A` be an `S`-algebra. If the columns of `C` lie in the `S`-span of the columns of `B`,
then `C = B U` for a matrix `U` with entries in `S`. Adapted from
`New.Filling.exists_isIntMatrix_mul_eq` in `src/New/Spanning/RemainingTerms/Discriminants.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_mul_map_eq_of_span_le {S A : Type*} [CommSemiring S] [CommSemiring A]
    [Algebra S A] {B : Matrix m ι A} {C : Matrix m κ A}
    (h : Submodule.span S (Set.range C.col) ≤ Submodule.span S (Set.range B.col)) :
    ∃ U : Matrix ι κ S, B * U.map (algebraMap S A) = C := by
  choose c hc using fun j ↦
    Submodule.mem_span_range_iff_exists_fun S |>.1 (h (Submodule.subset_span ⟨j, rfl⟩))
  refine ⟨Matrix.of fun i j ↦ c j i, Matrix.ext fun k j ↦ ?_⟩
  have := congrFun (hc j) k
  simp only [Finset.sum_apply, Pi.smul_apply, col_apply] at this
  simp only [Algebra.smul_def] at this
  simp only [Matrix.mul_apply, map_apply, of_apply, ← this, mul_comm]

section SubalgebraSpan

variable {T A : Type*} [CommSemiring T] [CommSemiring A] [Algebra T A] {S : Subalgebra T A}
  {o : Type*}

/-- A vector lies in the `S`-span of the columns of a matrix `M` exactly when it is `M y` for a
vector `y` with entries in `S`. -/
theorem mem_span_col_iff [Fintype o] {M : Matrix m o A} {x : m → A} :
    x ∈ Submodule.span S (Set.range M.col) ↔ ∃ y : o → A, (∀ j, y j ∈ S) ∧ M *ᵥ y = x := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ c j, fun j ↦ (c j).property, funext fun i ↦ ?_⟩
    simp [mulVec, dotProduct, Finset.sum_apply, Subalgebra.smul_def, mul_comm]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun j ↦ ⟨y j, hy j⟩, funext fun i ↦ ?_⟩
    simp [mulVec, dotProduct, Finset.sum_apply, Subalgebra.smul_def, mul_comm]

/-- The `S`-span of the columns of a matrix `M` is the image of `Sⁿ` under `M`. -/
theorem coe_span_col_eq_image [Fintype o] (M : Matrix m o A) :
    (Submodule.span S (Set.range M.col) : Set (m → A)) =
      (M *ᵥ ·) '' Set.univ.pi fun _ ↦ (S : Set A) := by
  ext x
  simp [mem_span_col_iff, Set.mem_image]

/-- `x` lies in the `S`-span of the columns of `w ∈ GL_n(A)` exactly when `w⁻¹ x` has entries
in `S`. -/
theorem GeneralLinearGroup.mem_span_col_iff_mulVec_inv_mem [Fintype o] [DecidableEq o]
    (w : GL o A) {x : o → A} :
    x ∈ Submodule.span S (Set.range (w : Matrix o o A).col) ↔
      ∀ i, (((w⁻¹ : GL o A) : Matrix o o A) *ᵥ x) i ∈ S := by
  rw [mem_span_col_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [mulVec_mulVec, Units.inv_mul, one_mulVec]
  · intro h
    exact ⟨_, h, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩

/-- The `S`-span of the columns of `w ∈ GL_n(A)` is the preimage of `Sⁿ` under `w⁻¹`. -/
theorem GeneralLinearGroup.coe_span_col_eq_preimage [Fintype o] [DecidableEq o] (w : GL o A) :
    (Submodule.span S (Set.range (w : Matrix o o A).col) : Set (o → A)) =
      (((w⁻¹ : GL o A) : Matrix o o A) *ᵥ ·) ⁻¹' Set.univ.pi fun _ ↦ (S : Set A) := by
  ext x
  simp [mem_span_col_iff_mulVec_inv_mem]

/-- If every column of `B` lies in the `S`-span of the columns of `w ∈ GL_n(A)`, then `w⁻¹ B` has
entries in `S`. -/
theorem GeneralLinearGroup.inv_mul_mem_matrix_of_col_mem_span [Fintype o] [DecidableEq o]
    (w : GL o A) {B : Matrix o o A}
    (hB : ∀ j, B.col j ∈ Submodule.span S (Set.range (w : Matrix o o A).col)) :
    ((w⁻¹ : GL o A) : Matrix o o A) * B ∈ S.matrix := Subalgebra.mem_matrix.2 fun i j ↦ by
  simpa [mulVec, dotProduct, Matrix.mul_apply] using
    (mem_span_col_iff_mulVec_inv_mem w).1 (hB j) i

/-- The `S`-span of the columns of the identity matrix is `Sⁿ`. -/
@[simp]
theorem mem_span_col_one_iff [Finite o] [DecidableEq o] {x : o → A} :
    x ∈ Submodule.span S (Set.range (1 : Matrix o o A).col) ↔ ∀ i, x i ∈ S := by
  have := Fintype.ofFinite o
  simpa using GeneralLinearGroup.mem_span_col_iff_mulVec_inv_mem (S := S) (1 : GL o A) (x := x)

end SubalgebraSpan

section ChangeOfGenerators

open Submodule

/-- Changing the generators of a column span by an invertible matrix over the
coefficient ring preserves the span, including for rectangular matrices over an algebra. -/
@[simp]
theorem span_col_mul_map_algebraMap {R A m n : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Fintype n] [DecidableEq n] (M : Matrix m n A) (U : GL n R) :
    span R (Set.range (M * U.val.map (algebraMap R A)).col) = span R (Set.range M.col) := by
  let g := (Matrix.mulVecBilin R R M).comp ((Algebra.linearMap R A).compLeft n)
  have he (V : GL n R) :
      span R (Set.range (M * V.val.map (algebraMap R A)).col) = Submodule.map g ⊤ := by
    -- The map g extends scalars entrywise and then multiplies by M.
    have hcol : (M * V.val.map (algebraMap R A)).col = g ∘ V.val.col :=
      funext fun _ ↦ Matrix.col_mul_eq_mulVec_col
    rw [hcol, ← V.span_range_col_eq_top, Submodule.map_span, Set.range_comp]
  simpa only [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] using
    (he U).trans (he 1).symm

/-- Changing the generators of a row span by an invertible matrix over the
coefficient ring preserves the span, including for rectangular matrices over an algebra. -/
@[simp]
theorem span_row_map_algebraMap_mul {R A m n : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Fintype m] [DecidableEq m] (U : GL m R) (M : Matrix m n A) :
    span R (Set.range (U.val.map (algebraMap R A) * M).row) = span R (Set.range M.row) := by
  let g := (M.vecMulLinear.restrictScalars R).comp ((Algebra.linearMap R A).compLeft m)
  have he (V : GL m R) :
      span R (Set.range (V.val.map (algebraMap R A) * M).row) = Submodule.map g ⊤ := by
    -- The map g extends scalars entrywise and then multiplies by M.
    have hrow : (V.val.map (algebraMap R A) * M).row = g ∘ V.val.row :=
      funext fun _ ↦ Matrix.row_mul_eq_vecMul_row
    rw [hrow, ← V.span_range_row_eq_top, Submodule.map_span, Set.range_comp]
  simpa only [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul] using
    (he U).trans (he 1).symm

end ChangeOfGenerators

section SubalgebraSpanRing

variable {T A : Type*} [CommRing T] [CommRing A] [Algebra T A] {S : Subalgebra T A} {o : Type*}

/-- Let `B` be a matrix with a left inverse. If the columns of `B` and of `C` span the same
`S`-submodule, then `C = B k` for an invertible matrix `k` over `S`. -/
theorem exists_eq_mul_map_of_span_col_eq [Fintype m] [Fintype o] [DecidableEq o]
    {B C : Matrix m o A} (hB : ∃ l : Matrix o m A, l * B = 1)
    (h : Submodule.span S (Set.range B.col) = Submodule.span S (Set.range C.col)) :
    ∃ k : GL o S, C = B * (GeneralLinearGroup.map S.val.toRingHom k : Matrix o o A) := by
  obtain ⟨l, hl⟩ := hB
  obtain ⟨U, hU⟩ := exists_mul_map_eq_of_span_le h.ge
  obtain ⟨V, hV⟩ := exists_mul_map_eq_of_span_le h.le
  -- `B U V = B` and `C V U = C`; cancel `B` by `l`, then descend along `S ⊆ A`.
  have hUV : U * V = 1 := by
    refine map_injective (f := algebraMap S A) Subtype.val_injective ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    calc U.map (algebraMap S A) * V.map (algebraMap S A)
      _ = l * (B * U.map (algebraMap S A) * V.map (algebraMap S A)) := by
        simp only [← Matrix.mul_assoc, hl, Matrix.one_mul]
      _ = 1 := by rw [hU, hV, hl]
  exact ⟨⟨U, V, hUV, mul_eq_one_comm.1 hUV⟩, hU.symm⟩

/-- Two invertible matrices whose columns span the same `S`-submodule differ by an invertible
matrix over `S` on the right. -/
theorem GeneralLinearGroup.exists_eq_mul_map_of_span_col_eq [Fintype o] [DecidableEq o]
    {u u' : GL o A}
    (h : Submodule.span S (Set.range (u : Matrix o o A).col) =
      Submodule.span S (Set.range (u' : Matrix o o A).col)) :
    ∃ k : GL o S, u' = u * map S.val.toRingHom k := by
  obtain ⟨k, hk⟩ := Matrix.exists_eq_mul_map_of_span_col_eq ⟨_, u.inv_mul⟩ h
  exact ⟨k, Units.ext hk⟩

end SubalgebraSpanRing

/-- Let `A` be an `S`-algebra. The `S`-linear combination of the columns of `B` with coefficients
`d` is `B` applied to the image of `d` in `A`. -/
theorem linearCombination_col_eq_mulVec {S A : Type*} [CommSemiring S] [Semiring A]
    [Algebra S A] (B : Matrix m ι A) (d : ι → S) :
    Fintype.linearCombination S B.col d = B *ᵥ fun j ↦ algebraMap S A (d j) := by
  funext k
  simp [Fintype.linearCombination_apply, Finset.sum_apply, Algebra.smul_def, mulVec, dotProduct,
    Algebra.commutes]

/-- Let `A` be an `R`-algebra and `b` a basis of a submodule `U` of `m → R`. The `A`-span of the
coordinatewise image of `U` in `m → A` is the column space over `A` of the matrix of `b`. -/
theorem _root_.Submodule.span_image_algebraMap_eq_range_mulVecLin {A : Type*} [CommSemiring A]
    [Algebra R A] (U : Submodule R (m → R)) (b : Module.Basis ι R U) :
    Submodule.span A ((fun (v : m → R) k ↦ algebraMap R A (v k)) '' U) =
      LinearMap.range ((of fun k j ↦ (b j : m → R) k).map (algebraMap R A)).mulVecLin := by
  -- The coordinatewise image is the `R`-linear map `f`.
  let f : (m → R) →ₗ[R] m → A := ((Algebra.ofId R A).compLeft m).toLinearMap
  have hf : ⇑f = fun (v : m → R) k ↦ algebraMap R A (v k) := by
    ext v k
    simp [f]
  -- The images of the `b j` are the columns of the mapped matrix.
  have hcol : f ∘ U.subtype ∘ b = ((of fun k j ↦ (b j : m → R) k).map (algebraMap R A)).col := by
    ext j k
    simp [f]
  have hU : (U : Set (m → R)) = Submodule.span R (Set.range (U.subtype ∘ b)) := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  -- `A`-spans absorb `R`-spans.
  have hspan : Submodule.span A (f '' Submodule.span R (Set.range (U.subtype ∘ b))) =
      Submodule.span A (Set.range (f ∘ U.subtype ∘ b)) := by
    rw [← Submodule.map_coe, Submodule.map_span, Submodule.span_span_of_tower, ← Set.range_comp]
  rw [← hf, hU, hspan, hcol, range_mulVecLin]

section Field

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

omit [Fintype m] in
/-- If `x` has full column rank and its column space is contained in that of `y`, then `x`
is `y` times an invertible matrix on the right, provided they have the same column index type. -/
theorem exists_mul_GL_eq_of_range_le [DecidableEq n] {x y : Matrix m n K}
    (hx : Function.Injective x.mulVecLin) (h : LinearMap.range x.mulVecLin ≤
      LinearMap.range y.mulVecLin) : ∃ t : GL n K, y * (t : Matrix n n K) = x := by
  obtain ⟨t, ht⟩ := exists_mul_eq_of_range_le fun j ↦ h (x.col_mem_range_mulVecLin j)
  rw [← ht, mulVecLin_mul, LinearMap.coe_comp] at hx
  have ht_inj : Function.Injective t.mulVecLin := hx.of_comp
  rw [Matrix.coe_mulVecLin] at ht_inj
  obtain ⟨g, rfl⟩ := mulVec_injective_iff_isUnit.mp ht_inj
  exact ⟨g, ht⟩

omit [Fintype m] in
/-- If matrix-vector multiplication by `y` is injective, then `a ↦ y * a` is a bijection from
`GL_n(K)` onto the matrices with the same column space as `y`. -/
noncomputable def GeneralLinearGroup.equivRangeMulVecLinEq [DecidableEq n] {y : Matrix m n K}
    (hy : Function.Injective y.mulVec) :
    GL n K ≃ {x : Matrix m n K // LinearMap.range x.mulVecLin = LinearMap.range y.mulVecLin} :=
  .ofBijective (fun a ↦ ⟨y * (a : Matrix n n K), by
      rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
      exact LinearMap.range_eq_top.2 <| mulVec_surjective_iff_isUnit.2 a.isUnit⟩) <| by
    refine ⟨fun a a' h ↦ Units.ext <| mul_left_cancel_of_mulVec_injective hy
      (congrArg Subtype.val h), fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := exists_mul_GL_eq_of_range_le hy x.property.ge
    refine ⟨a⁻¹, Subtype.ext ?_⟩
    simp only [← ha, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

omit [Fintype m] in
@[simp]
theorem GeneralLinearGroup.coe_equivRangeMulVecLinEq_apply [DecidableEq n] {y : Matrix m n K}
    (hy : Function.Injective y.mulVec) (a : GL n K) :
    (equivRangeMulVecLinEq hy a : Matrix m n K) = y * (a : Matrix n n K) :=
  (rfl)

/-- **The Fredholm alternative for matrices.** Over a field, `v` lies in the column range of `A`
if and only if it is orthogonal, for the dot product, to every `z` with `z ᵥ* A = 0`. -/
theorem mem_range_mulVecLin_iff_forall_vecMul_eq_zero (A : Matrix m n K) (v : m → K) :
    v ∈ LinearMap.range A.mulVecLin ↔ ∀ z, z ᵥ* A = 0 → z ⬝ᵥ v = 0 := by
  classical
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩ z hz
    rw [mulVecLin_apply, dotProduct_mulVec, hz, zero_dotProduct]
  · refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v).mp fun φ hφ => ?_
    -- Every linear functional on `m → K` is the dot product with some `z`.
    obtain ⟨z, rfl⟩ := (dotProductEquiv K m).surjective φ
    refine h z (funext fun j => ?_)
    have := (Submodule.mem_dualAnnihilator _).mp hφ _ (LinearMap.mem_range_self _ (Pi.single j 1))
    rwa [dotProductEquiv_apply_apply, mulVecLin_apply, dotProduct_mulVec,
      dotProduct_single_one] at this

/-- **The row space is the orthogonal complement of the kernel.** Over a field, a vector lies in
the range of `Aᵀ` exactly when its dot product with every vector of the kernel of `A` vanishes.
This is the Fredholm alternative `Matrix.mem_range_mulVecLin_iff_forall_vecMul_eq_zero` for
`Aᵀ`. -/
theorem mem_range_mulVecLin_transpose_iff (A : Matrix m n K) (f : n → K) :
    f ∈ LinearMap.range Aᵀ.mulVecLin ↔ ∀ g ∈ LinearMap.ker A.mulVecLin, f ⬝ᵥ g = 0 := by
  simp_rw [mem_range_mulVecLin_iff_forall_vecMul_eq_zero, LinearMap.mem_ker, mulVecLin_apply,
    vecMul_transpose, dotProduct_comm _ f]

/-- Over a field with an involution, a vector lies in the range of `Aᴴ` if and only if it is
orthogonal to `ker A` under the sesquilinear pairing `(w, v) ↦ star w ⬝ᵥ v`. -/
theorem mem_range_mulVecLin_conjTranspose_iff [StarRing K] (A : Matrix m n K) (v : n → K) :
    v ∈ LinearMap.range Aᴴ.mulVecLin ↔ ∀ w ∈ LinearMap.ker A.mulVecLin, star w ⬝ᵥ v = 0 := by
  rw [mem_range_mulVecLin_iff_forall_vecMul_eq_zero]
  constructor
  · intro h w hw
    exact h (star w) (by rw [← star_mulVec, ← mulVecLin_apply, LinearMap.mem_ker.1 hw, star_zero])
  · intro h z hz
    have hker : star z ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      have hs := congrArg star hz
      rwa [star_vecMul, conjTranspose_conjTranspose, star_zero] at hs
    simpa only [star_star] using h (star z) hker

/-- Over a field with an involution, two matrices with the same column index type satisfy
`ker A ≤ ker B` if and only if `range Bᴴ ≤ range Aᴴ`. -/
theorem ker_mulVecLin_le_iff_range_conjTranspose_le [StarRing K] {k : Type*} [Fintype k]
    (A : Matrix m n K) (B : Matrix k n K) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin := by
  constructor
  · exact fun h _ hy ↦ (mem_range_mulVecLin_conjTranspose_iff A _).2 fun w hw ↦
      (mem_range_mulVecLin_conjTranspose_iff B _).1 hy w (h hw)
  · intro h w hw
    classical
    refine LinearMap.mem_ker.2 (funext fun i ↦ ?_)
    have hcol : Bᴴ.col i ∈ LinearMap.range Aᴴ.mulVecLin := h (Bᴴ.col_mem_range_mulVecLin i)
    have h0 := (mem_range_mulVecLin_conjTranspose_iff A _).1 hcol w hw
    rw [← mulVec_single_one, dotProduct_mulVec, ← star_mulVec, dotProduct_single_one] at h0
    simpa only [Pi.zero_apply, Pi.star_apply, star_eq_zero, mulVecLin_apply] using h0

/-- Over a field with an involution, two matrices with the same column index type have the same
kernel if and only if their conjugate transposes have the same range. -/
theorem ker_mulVecLin_eq_iff_range_conjTranspose_eq [StarRing K] {k : Type*} [Fintype k]
    (A : Matrix m n K) (B : Matrix k n K) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin ↔
      LinearMap.range Aᴴ.mulVecLin = LinearMap.range Bᴴ.mulVecLin := by
  simp only [le_antisymm_iff, ker_mulVecLin_le_iff_range_conjTranspose_le, and_comm]

omit [Fintype n] in
/-- A matrix over a field with linearly independent columns has a left inverse. -/
theorem exists_mul_eq_one_of_linearIndependent_col [Finite n] [DecidableEq n] {x : Matrix m n K}
    (hx : LinearIndependent K x.col) : ∃ l : Matrix n m K, l * x = 1 := by
  classical
  cases nonempty_fintype n
  obtain ⟨g, hg⟩ := x.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 hx))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  rw [← Matrix.toMatrix'_mulVecLin x, ← LinearMap.toMatrix'_comp, hg,
    LinearMap.toMatrix'_id]

/-- Let `A` be a `K`-algebra. If `x` is a matrix over the field `K` with linearly independent
columns and `a` is an invertible matrix over `A`, then `x a`, read over `A`, has a left inverse.
Adapted from `New.Filling.hasLeftInv_finAdeleMatrix_mul` in
`src/New/Spanning/RemainingTerms/Discriminants.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_mul_map_mul_eq_one_of_linearIndependent_col {A : Type*} [CommRing A]
    [Algebra K A] [DecidableEq n] {x : Matrix m n K} (hx : LinearIndependent K x.col)
    (a : GL n A) : ∃ l : Matrix n m A, l * (x.map (algebraMap K A) * (a : Matrix n n A)) = 1 := by
  obtain ⟨l, hl⟩ := exists_mul_eq_one_of_linearIndependent_col hx
  refine ⟨((a⁻¹ : GL n A) : Matrix n n A) * l.map (algebraMap K A), ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (l.map _), ← Matrix.map_mul, hl,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  exact a.inv_mul

omit [Fintype n] in
/-- For a finite index type `m`, every subspace `L` of `m → K` has a basis matrix
`y : Matrix m (Fin (Module.finrank K L)) K` admitting a left inverse `l` (`l * y = 1`) and having
column span `L`. Factored out of the proof of `New.Filling.exists_isKernelExtension` in
`src/New/Spanning/RemainingTerms/SiegelLemma.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem _root_.Submodule.exists_matrix_mul_eq_one_range_mulVecLin_eq (L : Submodule K (m → K)) :
    ∃ (y : Matrix m (Fin (Module.finrank K L)) K) (l : Matrix (Fin (Module.finrank K L)) m K),
      l * y = 1 ∧ LinearMap.range y.mulVecLin = L := by
  classical
  let b : Module.Basis (Fin (Module.finrank K L)) K L := Module.finBasis K L
  let y : Matrix m (Fin (Module.finrank K L)) K := Matrix.of fun p j ↦ (b j : m → K) p
  have hcol : y.col = L.subtype ∘ b := by
    ext j p
    simp [y]
  obtain ⟨l, hl⟩ := exists_mul_eq_one_of_linearIndependent_col
    (hcol ▸ b.linearIndependent.map' L.subtype (Submodule.ker_subtype L))
  refine ⟨y, l, hl, ?_⟩
  rw [Matrix.range_mulVecLin, hcol, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

omit [Fintype m] [Fintype n] in
/-- Every set `S` of vectors in `n → K` contains the nonzero columns of a square matrix whose
columns span the same subspace as `S`: a linearly independent subset of `S` spanning `span S` has
at most `card n` elements, so it can be padded with zero columns. -/
theorem exists_col_mem_insert_zero_and_span_range_col_eq [Finite n] (S : Set (n → K)) :
    ∃ X : Matrix n n K, (∀ j, X.col j ∈ insert 0 S) ∧
      Submodule.span K (Set.range X.col) = Submodule.span K S := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K S
  have : Fintype b := hli.setFinite.fintype
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (hli.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card K))
  let v : n → n → K := Function.extend f Subtype.val 0
  have hv (j : n) : v j ∈ insert 0 (b : Set (n → K)) := by
    by_cases hj : ∃ a, f a = j
    · obtain ⟨a, rfl⟩ := hj
      simp [v, f.injective.extend_apply]
    · simp [v, Function.extend_apply' _ _ _ hj]
  have hcol : (of fun i j ↦ v j i).col = v := by
    ext j i
    rw [col_apply, of_apply]
  refine ⟨of fun i j ↦ v j i, ?_, ?_⟩
  · rw [hcol]
    exact fun j ↦ Set.insert_subset_insert hbS (hv j)
  rw [hcol, ← hspan]
  refine le_antisymm ?_ (Submodule.span_mono fun x hx ↦ ⟨f ⟨x, hx⟩, ?_⟩)
  · exact (Submodule.span_mono (Set.range_subset_iff.2 hv)).trans_eq Submodule.span_insert_zero
  · exact f.injective.extend_apply Subtype.val 0 ⟨x, hx⟩

end Field

section Succ

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- A matrix `H` with columns in a submodule `L` of `R^(n+1)` has column range `L` if every vector
of `L` agrees with a vector of the column range below the top row, and every vector of `L`
supported on the top row lies in the column range. -/
theorem range_mulVecLin_eq_of_succ {n : ℕ} {L : Submodule R (Fin (n + 1) → R)}
    {H : Matrix (Fin (n + 1)) ι R} (hcol : ∀ j, H.col j ∈ L)
    (htail : ∀ x ∈ L, ∃ c, ∀ i : Fin n, (H *ᵥ c) i.succ = x i.succ)
    (hsingle : ∀ a, Pi.single 0 a ∈ L → Pi.single 0 a ∈ LinearMap.range H.mulVecLin) :
    LinearMap.range H.mulVecLin = L := by
  have hle : LinearMap.range H.mulVecLin ≤ L := by
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
    exact hcol
  refine le_antisymm hle fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := htail x hx
  -- The difference of `x` and `H *ᵥ c` is supported on the top row.
  have hy : x - H *ᵥ c = Pi.single 0 ((x - H *ᵥ c) 0) := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [hc i]
  have hmem := hsingle _ (hy ▸ sub_mem hx (hle ⟨c, rfl⟩))
  rw [← hy] at hmem
  simpa using add_mem hmem (LinearMap.mem_range_self H.mulVecLin c)

end Succ

section OuterProduct

variable {R m n : Type*} [CommSemiring R] [Fintype n]

/-- Every vector `A *ᵥ v` lies in the line spanned by `y` if and only if `A` is an outer product
`vecMulVec y ξ`. -/
theorem forall_mulVec_mem_span_singleton_iff {A : Matrix m n R} {y : m → R} :
    (∀ v, A *ᵥ v ∈ Submodule.span R {y}) ↔ ∃ ξ, A = vecMulVec y ξ := by
  classical
  constructor
  · intro h
    choose ξ hξ using fun k ↦ Submodule.mem_span_singleton.mp (h (Pi.single k 1))
    refine ⟨ξ, ?_⟩
    ext j k
    simpa [mulVec_single_one, vecMulVec_apply, mul_comm] using (congrFun (hξ k) j).symm
  · rintro ⟨ξ, rfl⟩ v
    rw [vecMulVec_mulVec, op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)

end OuterProduct

section RowRange

open LinearMap

variable {A : Type*} [Semiring A] {ι κ ι' κ' : Type*} [Fintype ι]

/-- Each row of a matrix lies in the range of right multiplication by it: it is the image of the
corresponding standard basis vector. -/
theorem row_mem_range_vecMulLinear (e : Matrix ι κ A) (i : ι) :
    e i ∈ range e.vecMulLinear := by
  classical
  exact ⟨Pi.single i 1, Matrix.single_one_vecMul i e⟩

/-- The `f`-semilinear map between the ranges of right multiplication of row vectors by a matrix
`e` and by its entrywise image `e.map f` under a ring homomorphism `f`, applying `f` to every
coordinate. For an idempotent `e` this is the map `Aⁿ e → Bⁿ f(e)`. -/
def rangeVecMulLinearMap {B : Type*} [Semiring B] (e : Matrix ι ι' A) (f : A →+* B) :
    range e.vecMulLinear →ₛₗ[f] range (e.map f).vecMulLinear where
  toFun v := ⟨f ∘ v, by
    obtain ⟨u, hu⟩ := v.property
    exact ⟨f ∘ u, funext fun i ↦ by simp [← hu, RingHom.map_vecMul]⟩⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by simp

@[simp]
theorem coe_rangeVecMulLinearMap_apply {B : Type*} [Semiring B] (e : Matrix ι ι' A) (f : A →+* B)
    (v : range e.vecMulLinear) : (e.rangeVecMulLinearMap f v : ι' → B) = f ∘ v :=
  (rfl)

/-- A ring equivalence `σ : A ≃+* B` induces a `σ`-semilinear isomorphism between the row ranges
of a rectangular matrix `e` and of `e.map σ`, using `rangeVecMulLinearMap` in both directions. -/
def rangeVecMulLinearEquiv {B : Type*} [Semiring B] (e : Matrix ι ι' A) (σ : A ≃+* B) :
    haveI := RingHomInvPair.of_ringEquiv σ
    haveI := RingHomInvPair.of_ringEquiv_symm σ
    range e.vecMulLinear ≃ₛₗ[(σ : A →+* B)] range (e.map σ).vecMulLinear :=
  haveI := RingHomInvPair.of_ringEquiv σ
  haveI := RingHomInvPair.of_ringEquiv_symm σ
  let f := e.rangeVecMulLinearMap (σ : A →+* B)
  let g := (e.map σ).rangeVecMulLinearMap (σ.symm : B →+* A)
  { toFun := fun v ↦ ⟨(f v : ι' → B), (f v).property⟩
    invFun := fun w ↦ ⟨(g w : ι' → A), by
      simpa [Matrix.map_map, Function.comp_def] using (g w).property⟩
    map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add σ _ _
    map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_mul σ _ _
    left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ σ.symm_apply_apply _
    right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ σ.apply_symm_apply _ }

@[simp]
theorem coe_rangeVecMulLinearEquiv_apply {B : Type*} [Semiring B] (e : Matrix ι ι' A)
    (σ : A ≃+* B) (v : range e.vecMulLinear) :
    (e.rangeVecMulLinearEquiv σ v : ι' → B) = σ ∘ v := (rfl)

@[simp]
theorem coe_rangeVecMulLinearEquiv_symm_apply {B : Type*} [Semiring B] (e : Matrix ι ι' A)
    (σ : A ≃+* B) (w : range (e.map σ).vecMulLinear) :
    ((e.rangeVecMulLinearEquiv σ).symm w : ι' → A) = σ.symm ∘ w := (rfl)

section FromBlocks

variable [Fintype κ]

/-- A row vector lies in the range of right multiplication by the block-diagonal matrix
`Matrix.fromBlocks e 0 0 f` exactly when its two parts lie in the ranges of `e` and of `f`. -/
theorem mem_range_vecMulLinear_fromBlocks_iff {e : Matrix ι ι' A} {f : Matrix κ κ' A}
    {v : ι' ⊕ κ' → A} :
    v ∈ range (fromBlocks e 0 0 f).vecMulLinear ↔
      v ∘ Sum.inl ∈ range e.vecMulLinear ∧ v ∘ Sum.inr ∈ range f.vecMulLinear := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u ∘ Sum.inl, ?_⟩, ⟨u ∘ Sum.inr, ?_⟩⟩ <;>
      rw [vecMulLinear_apply, vecMulLinear_apply, ← Sum.elim_comp_inl_inr u,
        vecMul_fromBlocks] <;> simp
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨Sum.elim a b, ?_⟩
    rw [← Sum.elim_comp_inl_inr v, ← ha, ← hb]; simp [vecMul_fromBlocks]

/-- **Block sums of matrices.** The range of right multiplication by the block-diagonal matrix
`Matrix.fromBlocks e 0 0 f` is the product of the ranges of `e` and of `f`. -/
def rangeVecMulLinearFromBlocksEquiv (e : Matrix ι ι' A) (f : Matrix κ κ' A) :
    range (fromBlocks e 0 0 f).vecMulLinear ≃ₗ[A]
      range e.vecMulLinear × range f.vecMulLinear where
  toFun v := (⟨(v : ι' ⊕ κ' → A) ∘ Sum.inl, (mem_range_vecMulLinear_fromBlocks_iff.1 v.property).1⟩,
    ⟨(v : ι' ⊕ κ' → A) ∘ Sum.inr, (mem_range_vecMulLinear_fromBlocks_iff.1 v.property).2⟩)
  invFun p := ⟨Sum.elim p.1 p.2, mem_range_vecMulLinear_fromBlocks_iff.2 ⟨p.1.property,
      p.2.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (Sum.elim_comp_inl_inr _)
  right_inv _ := rfl

@[simp]
theorem coe_rangeVecMulLinearFromBlocksEquiv_apply_fst (e : Matrix ι ι' A) (f : Matrix κ κ' A)
    (v : range (fromBlocks e 0 0 f).vecMulLinear) :
    ((rangeVecMulLinearFromBlocksEquiv e f v).1 : ι' → A) = (v : ι' ⊕ κ' → A) ∘ Sum.inl := (rfl)

@[simp]
theorem coe_rangeVecMulLinearFromBlocksEquiv_apply_snd (e : Matrix ι ι' A) (f : Matrix κ κ' A)
    (v : range (fromBlocks e 0 0 f).vecMulLinear) :
    ((rangeVecMulLinearFromBlocksEquiv e f v).2 : κ' → A) = (v : ι' ⊕ κ' → A) ∘ Sum.inr := (rfl)

@[simp]
theorem coe_rangeVecMulLinearFromBlocksEquiv_symm_apply (e : Matrix ι ι' A) (f : Matrix κ κ' A)
    (p : range e.vecMulLinear × range f.vecMulLinear) :
    ((rangeVecMulLinearFromBlocksEquiv e f).symm p : ι' ⊕ κ' → A) =
      Sum.elim (p.1 : ι' → A) (p.2 : κ' → A) := (rfl)

end FromBlocks

end RowRange

section ColumnRange

open LinearMap MulOpposite

variable {R : Type*} [Semiring R] {ι ι' κ κ' : Type*}

section Fintype

variable [Fintype ι]

/-- Each column of a matrix lies in the range of its right-module column action: it is the image
of the corresponding standard basis vector. -/
theorem col_mem_range_mulVecBilin (M : Matrix ι' ι R) (j : ι) :
    M.col j ∈ range (M.mulVecBilin R Rᵐᵒᵖ) := by
  classical
  exact ⟨Pi.single j 1, by rw [mulVecBilin_apply, mulVec_single_one]⟩

/-- **Columns as rows over the opposite ring.** For `e : Matrix ι' ι R`, the column range
`range (e.mulVecBilin R Rᵐᵒᵖ)` is `Rᵐᵒᵖ`-linearly isomorphic via coordinatewise `unop` to the
row range of `eᵀ.map op` over `Rᵐᵒᵖ`. -/
def rangeVecMulLinearTransposeMapOpEquiv (e : Matrix ι' ι R) :
    range (eᵀ.map MulOpposite.op).vecMulLinear ≃ₗ[Rᵐᵒᵖ] range (mulVecBilin R Rᵐᵒᵖ e) :=
  let L' : (ι' → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (ι' → R) :=
    .piCongrRight fun _ ↦ (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  let L : (ι → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (ι → R) :=
    .piCongrRight fun _ ↦ (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  have hL : L'.toLinearMap ∘ₗ (eᵀ.map MulOpposite.op).vecMulLinear =
      mulVecBilin R Rᵐᵒᵖ e ∘ₗ L.toLinearMap := by
    ext v i; simp [L, L', vecMul, mulVec, dotProduct]
  (L'.submoduleMap _).trans <| .ofEq _ _ <| by
    rw [← range_comp, hL, range_comp_of_range_eq_top _ L.range]

@[simp]
theorem coe_rangeVecMulLinearTransposeMapOpEquiv_apply (e : Matrix ι' ι R)
    (v : range (eᵀ.map MulOpposite.op).vecMulLinear) :
    (rangeVecMulLinearTransposeMapOpEquiv e v : ι' → R) = MulOpposite.unop ∘ v := (rfl)

@[simp]
theorem coe_rangeVecMulLinearTransposeMapOpEquiv_symm_apply (M : Matrix ι' ι R)
    (v : range (M.mulVecBilin R Rᵐᵒᵖ)) :
    ((rangeVecMulLinearTransposeMapOpEquiv M).symm v : ι' → Rᵐᵒᵖ) = op ∘ v := by
  conv_rhs =>
    rw [← (rangeVecMulLinearTransposeMapOpEquiv M).apply_symm_apply v,
      coe_rangeVecMulLinearTransposeMapOpEquiv_apply]
  ext i; simp

/-- A column vector `v` lies in the column range of `M` iff `op ∘ v` lies in the row range of
`Mᵀ.map op`. -/
theorem mem_range_mulVecBilin_iff_op_comp {M : Matrix ι' ι R} {v : ι' → R} :
    v ∈ range (M.mulVecBilin R Rᵐᵒᵖ) ↔ op ∘ v ∈ range (M.transpose.map op).vecMulLinear := by
  refine ⟨fun hv ↦ ?_, fun hw ↦ ?_⟩
  · simpa only [coe_rangeVecMulLinearTransposeMapOpEquiv_symm_apply] using
      ((rangeVecMulLinearTransposeMapOpEquiv M).symm ⟨v, hv⟩).property
  · convert (rangeVecMulLinearTransposeMapOpEquiv M ⟨op ∘ v, hw⟩).property using 1
    ext i; simp

/-- The column range of any matrix with finitely many columns is finitely generated over `Rᵐᵒᵖ`. -/
instance finite_range_mulVecBilin (M : Matrix ι' ι R) :
    Module.Finite Rᵐᵒᵖ (range (M.mulVecBilin R Rᵐᵒᵖ)) :=
  Module.Finite.equiv (rangeVecMulLinearTransposeMapOpEquiv M)

/-- Applying `f : R →+* S` entrywise gives a `RingHom.op f`-semilinear map between the column
ranges of `M` and `M.map f`. -/
def rangeMulVecBilinMap {S : Type*} [Semiring S] (M : Matrix ι' ι R) (f : R →+* S) :
    range (M.mulVecBilin R Rᵐᵒᵖ) →ₛₗ[RingHom.op f] range ((M.map f).mulVecBilin S Sᵐᵒᵖ) :=
  ((rangeVecMulLinearTransposeMapOpEquiv (M.map f)).toLinearMap.comp
    ((LinearEquiv.ofEq _ _ (congrArg (fun N ↦ range N.vecMulLinear)
      (transpose_map_op_map_ringHom_op M f))).toLinearMap.comp
      ((M.transpose.map op).rangeVecMulLinearMap (RingHom.op f)))).comp
    (rangeVecMulLinearTransposeMapOpEquiv M).symm.toLinearMap

@[simp]
theorem coe_rangeMulVecBilinMap_apply {S : Type*} [Semiring S] (M : Matrix ι' ι R) (f : R →+* S)
    (v : range (M.mulVecBilin R Rᵐᵒᵖ)) :
    (M.rangeMulVecBilinMap f v : ι' → S) = f ∘ v := by ext i; simp [rangeMulVecBilinMap]

/-- Reindexing rows and columns via `Matrix.submatrix` induces an `Rᵐᵒᵖ`-linear isomorphism
between column ranges, acting by precomposition with `σ`. -/
def rangeMulVecBilinSubmatrixEquiv {ι₂ ι₂' : Type*} [Fintype ι₂] (M : Matrix ι' ι R)
    (σ : ι₂' ≃ ι') (τ : ι₂ ≃ ι) :
    range (M.mulVecBilin R Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] range ((M.submatrix σ τ).mulVecBilin R Rᵐᵒᵖ) where
  toFun v := ⟨(v : ι' → R) ∘ σ, by
    obtain ⟨u, hu⟩ := v.property
    exact ⟨u ∘ τ, by simp [mulVecBilin_apply, submatrix_mulVec_equiv, Function.comp_assoc, ← hu]⟩⟩
  invFun w := ⟨(w : ι₂' → R) ∘ σ.symm, by
    obtain ⟨u, hu⟩ := w.property
    refine ⟨u ∘ τ.symm, ?_⟩
    have hM : (M.submatrix σ τ).submatrix σ.symm τ.symm = M := by simp
    calc
      mulVecBilin R Rᵐᵒᵖ M (u ∘ τ.symm)
        = (M.submatrix σ τ).submatrix σ.symm τ.symm *ᵥ (u ∘ τ.symm) := by
            rw [mulVecBilin_apply, hM]
      _ = (M.submatrix σ τ *ᵥ u) ∘ σ.symm := by
            simp [submatrix_mulVec_equiv, Function.comp_assoc]
      _ = (w : ι₂' → R) ∘ σ.symm := by
            simpa [mulVecBilin_apply] using congrArg (· ∘ σ.symm) hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext <| funext fun i ↦ by simp
  right_inv w := Subtype.ext <| funext fun i₂ ↦ by simp

@[simp]
theorem coe_rangeMulVecBilinSubmatrixEquiv_apply {ι₂ ι₂' : Type*} [Fintype ι₂]
    (M : Matrix ι' ι R) (σ : ι₂' ≃ ι') (τ : ι₂ ≃ ι) (v : range (M.mulVecBilin R Rᵐᵒᵖ)) :
    (M.rangeMulVecBilinSubmatrixEquiv σ τ v : ι₂' → R) = (v : ι' → R) ∘ σ := (rfl)

@[simp]
theorem coe_rangeMulVecBilinSubmatrixEquiv_symm_apply {ι₂ ι₂' : Type*} [Fintype ι₂]
    (M : Matrix ι' ι R) (σ : ι₂' ≃ ι') (τ : ι₂ ≃ ι)
    (w : range ((M.submatrix σ τ).mulVecBilin R Rᵐᵒᵖ)) :
    ((M.rangeMulVecBilinSubmatrixEquiv σ τ).symm w : ι' → R) = (w : ι₂' → R) ∘ σ.symm := (rfl)

end Fintype

section FromBlocks

variable [Fintype ι] [Fintype κ]

/-- A column vector lies in the column range of `Matrix.fromBlocks e 0 0 f` iff its two halves
lie in the column ranges of `e` and `f`. -/
theorem mem_range_mulVecBilin_fromBlocks_iff {e : Matrix ι' ι R} {f : Matrix κ' κ R}
    {v : ι' ⊕ κ' → R} :
    v ∈ range ((fromBlocks e 0 0 f).mulVecBilin R Rᵐᵒᵖ) ↔
      v ∘ Sum.inl ∈ range (e.mulVecBilin R Rᵐᵒᵖ) ∧
        v ∘ Sum.inr ∈ range (f.mulVecBilin R Rᵐᵒᵖ) := by
  rw [mem_range_mulVecBilin_iff_op_comp]
  simp only [fromBlocks_transpose, transpose_zero, fromBlocks_map, Matrix.map_zero _ op_zero]
  rw [mem_range_vecMulLinear_fromBlocks_iff, mem_range_mulVecBilin_iff_op_comp,
    mem_range_mulVecBilin_iff_op_comp]
  rfl

/-- **Block sums on column ranges.** The column range of `Matrix.fromBlocks e 0 0 f` is the
product of the column ranges of `e` and `f`. -/
def rangeMulVecBilinFromBlocksEquiv (e : Matrix ι' ι R) (f : Matrix κ' κ R) :
    range ((fromBlocks e 0 0 f).mulVecBilin R Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ]
      range (e.mulVecBilin R Rᵐᵒᵖ) × range (f.mulVecBilin R Rᵐᵒᵖ) :=
  (rangeVecMulLinearTransposeMapOpEquiv (fromBlocks e 0 0 f)).symm.trans <|
    (LinearEquiv.ofEq _ _ (congrArg (fun N : Matrix (ι ⊕ κ) (ι' ⊕ κ') Rᵐᵒᵖ ↦ range N.vecMulLinear)
      (by simp [fromBlocks_transpose, fromBlocks_map]))).trans <|
      (rangeVecMulLinearFromBlocksEquiv (e.transpose.map op) (f.transpose.map op)).trans <|
        (rangeVecMulLinearTransposeMapOpEquiv e).prodCongr
          (rangeVecMulLinearTransposeMapOpEquiv f)

@[simp]
theorem coe_rangeMulVecBilinFromBlocksEquiv_apply_fst (e : Matrix ι' ι R) (f : Matrix κ' κ R)
    (v : range ((fromBlocks e 0 0 f).mulVecBilin R Rᵐᵒᵖ)) :
    ((rangeMulVecBilinFromBlocksEquiv e f v).1 : ι' → R) = (v : ι' ⊕ κ' → R) ∘ Sum.inl := by
  ext i; simp [rangeMulVecBilinFromBlocksEquiv]

@[simp]
theorem coe_rangeMulVecBilinFromBlocksEquiv_apply_snd (e : Matrix ι' ι R) (f : Matrix κ' κ R)
    (v : range ((fromBlocks e 0 0 f).mulVecBilin R Rᵐᵒᵖ)) :
    ((rangeMulVecBilinFromBlocksEquiv e f v).2 : κ' → R) = (v : ι' ⊕ κ' → R) ∘ Sum.inr := by
  ext i; simp [rangeMulVecBilinFromBlocksEquiv]

@[simp]
theorem coe_rangeMulVecBilinFromBlocksEquiv_symm_apply (e : Matrix ι' ι R) (f : Matrix κ' κ R)
    (p : range (e.mulVecBilin R Rᵐᵒᵖ) × range (f.mulVecBilin R Rᵐᵒᵖ)) :
    ((rangeMulVecBilinFromBlocksEquiv e f).symm p : ι' ⊕ κ' → R) =
      Sum.elim (p.1 : ι' → R) (p.2 : κ' → R) := by
  ext (i | i) <;> simp [rangeMulVecBilinFromBlocksEquiv]

end FromBlocks

section Comp

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Flattening on column ranges.** Let `M` be a matrix with entries in `Matrix κ κ R`. A vector of
`κ × κ` matrices lies in the column range of `M` exactly when each of its `κ` inner columns lies
in the column range of the flattening of `M`. So the column range of `M` is the group of `κ`-tuples
in the column range of the flattening. -/
def rangeMulVecBilinCompEquiv (M : Matrix ι' ι (Matrix κ κ R)) :
    (κ → range ((comp ι' ι κ κ R M).mulVecBilin R Rᵐᵒᵖ)) ≃+
      range (M.mulVecBilin (Matrix κ κ R) (Matrix κ κ R)ᵐᵒᵖ) where
  toFun v := ⟨fun i ↦ .of fun a b ↦ (v b : ι' × κ → R) (i, a), by
    choose y hy using fun b ↦ (v b).property
    refine ⟨fun j ↦ .of fun c b ↦ y b (j, c), ?_⟩
    ext i a b
    rw [mulVecBilin_apply, mulVec, dotProduct, Matrix.sum_apply, ← comp_mulVec_apply]
    exact congrFun (hy b) (i, a)⟩
  invFun w b := ⟨fun p ↦ (w : ι' → Matrix κ κ R) p.1 p.2 b, by
    obtain ⟨y, hy⟩ := w.property
    refine ⟨fun p ↦ y p.1 p.2 b, funext fun p ↦ ?_⟩
    rw [mulVecBilin_apply, comp_mulVec_apply, ← hy, mulVecBilin_apply, mulVec, dotProduct,
      Matrix.sum_apply]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_rangeMulVecBilinCompEquiv_apply (M : Matrix ι' ι (Matrix κ κ R))
    (v : κ → range ((comp ι' ι κ κ R M).mulVecBilin R Rᵐᵒᵖ)) (i : ι') (a b : κ) :
    (rangeMulVecBilinCompEquiv M v : ι' → Matrix κ κ R) i a b = (v b : ι' × κ → R) (i, a) :=
  (rfl)

@[simp]
theorem coe_rangeMulVecBilinCompEquiv_symm_apply (M : Matrix ι' ι (Matrix κ κ R))
    (w : range (M.mulVecBilin (Matrix κ κ R) (Matrix κ κ R)ᵐᵒᵖ)) (b : κ) (p : ι' × κ) :
    ((rangeMulVecBilinCompEquiv M).symm w b : ι' × κ → R) p =
      (w : ι' → Matrix κ κ R) p.1 p.2 b :=
  (rfl)

end Comp

end ColumnRange

/-- The column range of `1 : Matrix m m R` is `Rᵐᵒᵖ`-linearly isomorphic to `m → Rᵐᵒᵖ`. -/
def rangeMulVecBilinOneEquiv (m R : Type*) [Semiring R] [Fintype m] [DecidableEq m] :
    LinearMap.range ((1 : Matrix m m R).mulVecBilin R Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (m → Rᵐᵒᵖ) where
  toFun v := MulOpposite.op ∘ v
  invFun v := ⟨MulOpposite.unop ∘ v, ⟨MulOpposite.unop ∘ v, by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' r v := funext fun i ↦ MulOpposite.op_smul r ((v : m → R) i)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rangeMulVecBilinOneEquiv_apply {m R : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    (v : LinearMap.range ((1 : Matrix m m R).mulVecBilin R Rᵐᵒᵖ)) :
    rangeMulVecBilinOneEquiv m R v = MulOpposite.op ∘ (v : m → R) := (rfl)

@[simp]
theorem coe_rangeMulVecBilinOneEquiv_symm_apply {m R : Type*} [Semiring R] [Fintype m]
    [DecidableEq m] (v : m → Rᵐᵒᵖ) :
    ((rangeMulVecBilinOneEquiv m R).symm v : m → R) = MulOpposite.unop ∘ v := (rfl)

/-- When `Rᵐᵒᵖ` has the strong rank condition, `range ((1 : Matrix m m R).mulVecBilin R Rᵐᵒᵖ)`
has right `R`-rank `Fintype.card m`. -/
@[simp]
theorem finrank_range_mulVecBilin_one (R : Type*) [Semiring R] [StrongRankCondition Rᵐᵒᵖ]
    (m : Type*) [Fintype m] [DecidableEq m] :
    Module.finrank Rᵐᵒᵖ (LinearMap.range ((1 : Matrix m m R).mulVecBilin R Rᵐᵒᵖ)) =
      Fintype.card m :=
  (rangeMulVecBilinOneEquiv m R).finrank_eq.trans (Module.finrank_fintype_fun_eq_card Rᵐᵒᵖ)

/-- The column range of a diagonal matrix unit `Eᵢᵢ` is `Rᵐᵒᵖ`-linearly isomorphic to `Rᵐᵒᵖ`,
via coordinate evaluation at `i` and `Pi.single i`. -/
def rangeMulVecBilinSingleOneEquiv (R : Type*) [Semiring R] {m : Type*} [Fintype m]
    [DecidableEq m] (i : m) :
    LinearMap.range ((single i i (1 : R)).mulVecBilin R Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun w := MulOpposite.op ((w : m → R) i)
  invFun r := ⟨Pi.single i (MulOpposite.unop r), ⟨Pi.single i (MulOpposite.unop r), by
    rw [mulVecBilin_apply, Matrix.single_mulVec]
    ext j
    simp [Function.update_apply, Pi.single_apply]⟩⟩
  map_add' _ _ := MulOpposite.op_add _ _
  map_smul' r w := by simp
  left_inv w := Subtype.ext <| by
    obtain ⟨v, hv⟩ := w.property
    simp_rw [← hv, mulVecBilin_apply, Matrix.single_mulVec]
    ext j
    simp [Function.update_apply, Pi.single_apply]
  right_inv _ := by simp

@[simp]
theorem rangeMulVecBilinSingleOneEquiv_apply (R : Type*) [Semiring R] {m : Type*} [Fintype m]
    [DecidableEq m] (i : m) (w : LinearMap.range ((single i i (1 : R)).mulVecBilin R Rᵐᵒᵖ)) :
    rangeMulVecBilinSingleOneEquiv R i w = MulOpposite.op ((w : m → R) i) := (rfl)

@[simp]
theorem coe_rangeMulVecBilinSingleOneEquiv_symm_apply (R : Type*) [Semiring R] {m : Type*}
    [Fintype m] [DecidableEq m] (i : m) (r : Rᵐᵒᵖ) :
    ((rangeMulVecBilinSingleOneEquiv R i).symm r : m → R) =
      Pi.single i (MulOpposite.unop r) := (rfl)

/-- When `Rᵐᵒᵖ` has the strong rank condition, the column range of `Eᵢᵢ` has right `R`-rank `1`.
-/
@[simp]
theorem finrank_range_mulVecBilin_single_one (R : Type*) [Semiring R] [StrongRankCondition Rᵐᵒᵖ]
    {m : Type*} [Fintype m] [DecidableEq m] (i : m) :
    Module.finrank Rᵐᵒᵖ (LinearMap.range ((single i i (1 : R)).mulVecBilin R Rᵐᵒᵖ)) = 1 :=
  (rangeMulVecBilinSingleOneEquiv R i).finrank_eq.trans (Module.finrank_self Rᵐᵒᵖ)

/-- The column range of the `1 × 1` matrix `Matrix.uniqueRingEquiv.symm a` with entry `a` is the
principal right ideal `aR`, a submodule of `Rᵐᵒᵖ`: a column is sent to the opposite of its unique
entry. -/
def rangeMulVecBilinOfUniqueEquivSpan (R : Type*) [Semiring R] (m : Type*) [Unique m] (a : R) :
    LinearMap.range ((uniqueRingEquiv.symm a : Matrix m m R).mulVecBilin R Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ]
      Submodule.span Rᵐᵒᵖ {MulOpposite.op a} where
  toFun w := ⟨MulOpposite.op ((w : m → R) default), by
    obtain ⟨v, hv⟩ := w.property
    rw [← hv, Submodule.mem_span_singleton]
    exact ⟨MulOpposite.op (v default), by simp [mulVec, dotProduct]⟩⟩
  invFun x := ⟨fun _ ↦ MulOpposite.unop (x : Rᵐᵒᵖ), by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 x.property
    exact ⟨fun _ ↦ MulOpposite.unop r, funext fun _ ↦ by simp [mulVec, dotProduct, ← hr]⟩⟩
  map_add' _ _ := Subtype.ext (MulOpposite.op_add _ _)
  map_smul' r w := Subtype.ext (by simp)
  left_inv w := Subtype.ext (funext fun i ↦ by simp [Unique.eq_default i])
  right_inv _ := Subtype.ext (by simp)

@[simp]
theorem coe_rangeMulVecBilinOfUniqueEquivSpan_apply (R : Type*) [Semiring R] (m : Type*)
    [Unique m] (a : R)
    (w : LinearMap.range ((uniqueRingEquiv.symm a : Matrix m m R).mulVecBilin R Rᵐᵒᵖ)) :
    (rangeMulVecBilinOfUniqueEquivSpan R m a w : Rᵐᵒᵖ) = MulOpposite.op ((w : m → R) default) :=
  (rfl)

@[simp]
theorem coe_rangeMulVecBilinOfUniqueEquivSpan_symm_apply (R : Type*) [Semiring R] (m : Type*)
    [Unique m] (a : R) (x : Submodule.span Rᵐᵒᵖ {MulOpposite.op a}) :
    ((rangeMulVecBilinOfUniqueEquivSpan R m a).symm x : m → R) =
      fun _ ↦ MulOpposite.unop (x : Rᵐᵒᵖ) :=
  (rfl)

end Matrix

/-! ### Sums and intersections of column spans -/

open Matrix

namespace TauCeti

section SpanColSupInf

/-- The `R`-span of the columns of the block-diagonal matrix of `M` and `N` is the product of the
spans of the columns of `M` and of `N`. -/
theorem mem_span_col_fromBlocks_zero_iff {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    {m m' o o' : Type*} {M : Matrix m o A} {N : Matrix m' o' A} {v : m ⊕ m' → A} :
    v ∈ Submodule.span R (Set.range (fromBlocks M 0 0 N).col) ↔
      v ∘ Sum.inl ∈ Submodule.span R (Set.range M.col) ∧
        v ∘ Sum.inr ∈ Submodule.span R (Set.range N.col) := by
  -- Under `(m ⊕ m' → A) ≃ (m → A) × (m' → A)` the columns of the block matrix are those of `M` in
  -- the first factor and those of `N` in the second.
  set e := LinearEquiv.sumArrowLequivProdArrow m m' R A
  have h : e ∘ (fromBlocks M 0 0 N).col =
      Sum.elim (LinearMap.inl R _ _ ∘ M.col) (LinearMap.inr R _ _ ∘ N.col) :=
    funext fun j ↦ by cases j <;> ext <;> simp [e]
  have hv : v ∈ Submodule.span R (Set.range (fromBlocks M 0 0 N).col) ↔
      e v ∈ (Submodule.span R (Set.range (fromBlocks M 0 0 N).col)).map (e : _ →ₗ[R] _) := by
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rw [hv, Submodule.map_span, ← Set.range_comp, LinearEquiv.coe_toLinearMap, h,
    Set.Sum.elim_range, Set.range_comp, Set.range_comp, LinearMap.span_inl_union_inr,
    Submodule.mem_prod]
  -- The two components of `e v` are the restrictions of `v` to `m` and to `m'`.
  have h₁ : (e v).1 = v ∘ Sum.inl := funext (LinearEquiv.sumArrowLequivProdArrow_apply_fst v)
  have h₂ : (e v).2 = v ∘ Sum.inr := funext (LinearEquiv.sumArrowLequivProdArrow_apply_snd v)
  rw [h₁, h₂]

/-- **The block matrix `[X, -c; Y, c]` spans `L₁ × L₂`.** Let `L₁`, `L₂` be `R`-submodules of
`Aᵐ`, let the columns of `c` span `L₁ ∩ L₂`, and let `X` and `Y` have columns in `L₁` and in `L₂`
such that the columns of `X + Y` span `L₁ + L₂`. Then the columns of `[X, -c; Y, c]` span
`L₁ × L₂`. -/
theorem mem_span_col_fromBlocks_neg_iff {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    {m o p : Type*} {L₁ L₂ : Submodule R (m → A)} {X Y : Matrix m o A} {c : Matrix m p A}
    (hX : ∀ j, X.col j ∈ L₁) (hY : ∀ j, Y.col j ∈ L₂)
    (hc : Submodule.span R (Set.range c.col) = L₁ ⊓ L₂)
    (hd : Submodule.span R (Set.range (X + Y).col) = L₁ ⊔ L₂) {v : m ⊕ m → A} :
    v ∈ Submodule.span R (Set.range (fromBlocks X (-c) Y c).col) ↔
      v ∘ Sum.inl ∈ L₁ ∧ v ∘ Sum.inr ∈ L₂ := by
  set B := fromBlocks X (-c) Y c
  -- The columns of `B` lie in `L₁ × L₂`.
  have hle : Submodule.span R (Set.range B.col) ≤
      L₁.comap (LinearMap.funLeft R A Sum.inl) ⊓ L₂.comap (LinearMap.funLeft R A Sum.inr) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j | k, rfl⟩
    · exact ⟨hX j, hY j⟩
    · have hk := hc.le (Submodule.subset_span ⟨k, rfl⟩)
      exact ⟨L₁.neg_mem hk.1, hk.2⟩
  refine ⟨fun hv ↦ hle hv, fun ⟨hp, hq⟩ ↦ ?_⟩
  -- With `σ a = a ∘ inl + a ∘ inr`, `σ v ∈ L₁ + L₂` is `σ a` for some `a` in the span of the
  -- first columns of `B`, since `σ` maps those to the columns of `X + Y`.
  let σ : (m ⊕ m → A) →ₗ[R] m → A := LinearMap.funLeft R A Sum.inl + LinearMap.funLeft R A Sum.inr
  have hσ : σ ∘ (B.col ∘ Sum.inl) = (X + Y).col := funext fun j ↦ by ext i; simp [σ, B]
  obtain ⟨a, ha, haσ⟩ : ∃ a ∈ Submodule.span R (Set.range (B.col ∘ Sum.inl)), σ a = σ v := by
    have h : σ v ∈ Submodule.span R (Set.range (X + Y).col) := hd ▸ Submodule.add_mem_sup hp hq
    rwa [← hσ, Set.range_comp, ← Submodule.map_span, Submodule.mem_map] at h
  have ha' := Submodule.span_mono (Set.range_comp_subset_range _ _) ha
  obtain ⟨ha₁, ha₂⟩ := hle ha'
  -- The residual `r = v ∘ inr - a ∘ inr = a ∘ inl - v ∘ inl` lies in `L₁ ∩ L₂`, the span of `c`.
  set r := v ∘ Sum.inr - a ∘ Sum.inr
  have hr₁ : r = a ∘ Sum.inl - v ∘ Sum.inl := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (v ∘ Sum.inr)]
    exact haσ.symm
  have hr : r ∈ Submodule.span R (Set.range c.col) :=
    hc ▸ ⟨hr₁ ▸ L₁.sub_mem ha₁ hp, L₂.sub_mem hq ha₂⟩
  -- `v = a + τ r`, where `τ r = (-r, r)` lies in the span of the last columns of `B`.
  let τ : (m → A) →ₗ[R] m ⊕ m → A :=
    (LinearEquiv.sumArrowLequivProdArrow m m R A).symm.toLinearMap ∘ₗ
      (-LinearMap.id).prod LinearMap.id
  have hτ : τ ∘ c.col = B.col ∘ Sum.inr := funext fun k ↦ by ext (i | i) <;> simp [τ, B]
  have hτr : τ r ∈ Submodule.span R (Set.range B.col) := by
    refine Submodule.span_mono (Set.range_comp_subset_range Sum.inr _) ?_
    rw [← hτ, Set.range_comp, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hr
  have hv : v = a + τ r := by
    ext (i | i)
    · simp [τ, hr₁]
    · simp [τ, r]
  exact hv ▸ add_mem ha' hτr

variable {T A : Type*} [CommRing T] [CommRing A] [Algebra T A] {S : Subalgebra T A}
  {n : Type*} [Fintype n] [DecidableEq n]

open GeneralLinearGroup in
/-- **The determinants of the sum and the intersection of two lattices.** Let the columns of
`w₁`, `w₂ ∈ GL_n(A)` span the `S`-modules `L₁ = w₁ Sⁿ` and `L₂ = w₂ Sⁿ`, and let the columns of
`c`, `d ∈ GL_n(A)` span `L₁ ∩ L₂` and `L₁ + L₂`. Then `det c · det d = det w₁ · det w₂ · t` for a
unit `t` of `S`. -/
theorem exists_det_mul_det_eq_of_span_col_eq_inf_of_span_col_eq_sup {w₁ w₂ c d : GL n A}
    (hc : Submodule.span S (Set.range (c : Matrix n n A).col) =
      Submodule.span S (Set.range (w₁ : Matrix n n A).col) ⊓
        Submodule.span S (Set.range (w₂ : Matrix n n A).col))
    (hd : Submodule.span S (Set.range (d : Matrix n n A).col) =
      Submodule.span S (Set.range (w₁ : Matrix n n A).col) ⊔
        Submodule.span S (Set.range (w₂ : Matrix n n A).col)) :
    ∃ t : Sˣ, det c * det d = det w₁ * det w₂ * Units.map (S.val : S →* A) t := by
  -- Write each column of `d` as `x j + y j` with `x j ∈ L₁` and `y j ∈ L₂`.
  have hcol (j : n) : ∃ x ∈ Submodule.span S (Set.range (w₁ : Matrix n n A).col),
      ∃ y ∈ Submodule.span S (Set.range (w₂ : Matrix n n A).col),
        x + y = (d : Matrix n n A).col j :=
    Submodule.mem_sup.1 (hd ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose x hx y hy hxy using hcol
  set X : Matrix n n A := Matrix.of fun i j ↦ x j i
  set Y : Matrix n n A := Matrix.of fun i j ↦ y j i
  have hXY : X + Y = d := by
    ext i j
    simpa [X, Y] using congrFun (hxy j) i
  -- `det [X, -c; Y, c] = det c · det (X + Y)`, by the Schur complement of `c`.
  set M : Matrix (n ⊕ n) (n ⊕ n) A := fromBlocks X (-(c : Matrix n n A)) Y c
  have hdetM : M.det = (c : Matrix n n A).det * (d : Matrix n n A).det := by
    let := Units.invertible c
    rw [det_fromBlocks₂₂, neg_mul, mul_invOf_self, neg_mul, Matrix.one_mul, sub_neg_eq_add, hXY]
  -- The columns of `M` and of the block-diagonal matrix `W` of `w₁` and `w₂` both span `L₁ × L₂`.
  set W := fromBlocksGL (w₁, w₂)
  have hspan : Submodule.span S (Set.range (W : Matrix (n ⊕ n) (n ⊕ n) A).col) =
      Submodule.span S (Set.range M.col) := by
    ext v
    rw [coe_fromBlocksGL, mem_span_col_fromBlocks_zero_iff,
      mem_span_col_fromBlocks_neg_iff (X := X) (Y := Y) hx hy hc (hXY ▸ hd)]
  obtain ⟨k, hk⟩ := Matrix.exists_eq_mul_map_of_span_col_eq ⟨_, W.inv_mul⟩ hspan
  refine ⟨det k, Units.ext ?_⟩
  have h := congrArg Matrix.det hk
  rw [hdetM, det_mul, det_fromBlocksGL, ← val_det_apply (map _ k), val_det_map] at h
  simp [val_det_apply, h]

end SpanColSupInf

end TauCeti
