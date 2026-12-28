/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.LeastSquares.Matrix
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The columns of a matrix as Euclidean vectors

For a matrix `X : Matrix m ι 𝕜`, read as a design with rows indexed by observations `m` and
columns indexed by covariates `ι`, the `j`-th column `Matrix.col X j` is a vector of
`EuclideanSpace 𝕜 m`. This file names that vector and records its entries, its squared norm and
its inner products, and the span of the columns indexed by a finite set.

## Main definitions

* `Matrix.designCol X j`: the `j`-th column `Matrix.col X j` of `X`, as a vector of
  `EuclideanSpace 𝕜 m`.
* `Matrix.columnSpan X s`: the span of the columns of `X` indexed by `s`.

## Main results

* `Matrix.designCol_apply`, `Matrix.norm_designCol_sq`, `Matrix.inner_designCol`: entries, squared
  norm and inner products of a column; `⟪X_j, ε⟫` is the `j`-th coordinate of `Xᵀε`.
* `OrthonormalBasis.designCol_toBasis_toMatrix`: the columns of the matrix of a family in an
  orthonormal basis are the coordinate vectors of the family.
* `Matrix.toEuclideanLin_apply_single`: `X eⱼ = X_j`.
* `Matrix.toEuclideanLin_eq_zero_of_inner_designCol`: a linear combination of columns that is
  orthogonal to those columns vanishes.
* `Matrix.mem_columnSpan_iff`: the column span of `s` consists of the images `Xβ` of the vectors
  `β` vanishing outside `s`.
* `Matrix.columnSpan_le_iff`: the universal property of the column span.
* `Matrix.finrank_columnSpan_le`: `dim (columnSpan X s) ≤ |s|`.
* `Matrix.range_toEuclideanLin_submatrix`: the column span of `s` is the range of `X_s`, the
  restriction of `X` to the columns in `s`.
* `Matrix.isUnit_det_submatrix_conjTranspose_mul_self`: the Gram matrix `X_sᴴX_s` is invertible
  when `X_s` is injective.
* `Matrix.starProjection_columnSpan_apply`: the orthogonal projection onto the column span of `s`
  is `X_s (X_sᴴX_s)⁻¹X_sᴴ` when `X_sᴴX_s` is invertible.
-/

public section

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace Matrix

variable {𝕜 m ι : Type*}

/-- The `j`-th column `Matrix.col X j` of a design `X`, as a vector of `EuclideanSpace 𝕜 m`. -/
def designCol (X : Matrix m ι 𝕜) (j : ι) : EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 (X.col j)

/-- The `j`-th column of `X` is the column function `X.col j`, as a Euclidean vector. -/
theorem designCol_def (X : Matrix m ι 𝕜) (j : ι) : X.designCol j = WithLp.toLp 2 (X.col j) := by
  rfl

/-- The `i`-th entry of the `j`-th column of `X` is `X i j`. -/
@[simp]
theorem designCol_apply (X : Matrix m ι 𝕜) (j : ι) (i : m) : X.designCol j i = X i j := by
  rw [designCol_def, WithLp.ofLp_toLp, col_apply]

variable [Fintype m]

/-- The `j`-th column of the matrix of a family in an orthonormal basis is the coordinate vector of
the `j`-th member of the family. -/
@[simp]
theorem _root_.OrthonormalBasis.designCol_toBasis_toMatrix {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b : OrthonormalBasis m 𝕜 E) (v : ι → E)
    (j : ι) : (b.toBasis.toMatrix v).designCol j = b.repr (v j) := by
  ext i
  rw [designCol_apply, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]

/-- The squared norm of a column is the sum of the squares of its entries. -/
theorem norm_designCol_sq (X : Matrix m ι ℝ) (j : ι) : ‖X.designCol j‖ ^ 2 = ∑ i, X i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- A diagonal entry of the scaled Gram matrix is the scaled squared column norm. -/
theorem smul_transpose_mul_self_apply_same (X : Matrix m ι ℝ) (a : ℝ) (j : ι) :
    (a • (Xᵀ * X)) j j = a * ‖X.designCol j‖ ^ 2 := by
  rw [norm_designCol_sq]
  simp [Matrix.mul_apply, sq]

/-- The inner product of the `j`-th column of `X` with `ε` is the `j`-th coordinate of `Xᵀε`. -/
theorem inner_designCol [DecidableEq m] (X : Matrix m ι ℝ) (j : ι) (ε : EuclideanSpace ℝ m) :
    ⟪X.designCol j, ε⟫ = toEuclideanLin Xᵀ ε j := by
  simp [PiLp.inner_apply, mulVec, dotProduct, mul_comm]

/-- Correlations with the columns of `X * B` are obtained by applying `Bᵀ` to the
correlations with the columns of `X`. -/
theorem inner_designCol_mul {κ : Type*} [Fintype ι] (X : Matrix m ι ℝ) (B : Matrix ι κ ℝ)
    (j : κ) (e : EuclideanSpace ℝ m) :
    ⟪(X * B).designCol j, e⟫ = (Bᵀ *ᵥ fun l ↦ ⟪X.designCol l, e⟫) j := by
  classical
  simp only [inner_designCol, toLpLin_apply, WithLp.ofLp_toLp, transpose_mul, mulVec_mulVec]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype m] in
/-- The image of the `j`-th standard basis vector under `X` is the `j`-th column of `X`. -/
@[simp]
theorem toEuclideanLin_apply_single [RCLike 𝕜] (X : Matrix m ι 𝕜) (j : ι) :
    toEuclideanLin X (EuclideanSpace.single j 1) = X.designCol j := by
  ext i
  simp

/-- If `z` is supported on `S` and `Az` is orthogonal to the columns `a_j`, `j ∈ S`, then
`Az = 0`. -/
theorem toEuclideanLin_eq_zero_of_inner_designCol {A : Matrix m ι ℝ} {S : Finset ι}
    {z : EuclideanSpace ℝ ι} (hz : ∀ l ∉ S, z l = 0)
    (h : ∀ j ∈ S, ⟪A.designCol j, toEuclideanLin A z⟫ = 0) : toEuclideanLin A z = 0 := by
  classical
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_toEuclideanLin_eq_sum]
  simp_rw [← inner_designCol]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l ∈ S
  · rw [h l hl, zero_mul]
  · rw [hz l hl, mul_zero]

end Matrix

namespace Matrix

section Span

variable {𝕜 m ι : Type*} [Ring 𝕜]

/-- The span of the columns of the design `X` indexed by `s`. -/
def columnSpan (X : Matrix m ι 𝕜) (s : Finset ι) : Submodule 𝕜 (EuclideanSpace 𝕜 m) :=
  Submodule.span 𝕜 (X.designCol '' (s : Set ι))

theorem columnSpan_def (X : Matrix m ι 𝕜) (s : Finset ι) :
    X.columnSpan s = Submodule.span 𝕜 (X.designCol '' (s : Set ι)) :=
  (rfl)

@[simp]
theorem columnSpan_empty (X : Matrix m ι 𝕜) : X.columnSpan ∅ = ⊥ := by
  simp [columnSpan_def]

theorem designCol_mem_columnSpan (X : Matrix m ι 𝕜) {s : Finset ι} {j : ι} (hj : j ∈ s) :
    X.designCol j ∈ X.columnSpan s := by
  rw [columnSpan_def]
  exact Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))

/-- The column span of `s` is contained in a submodule exactly when every column indexed by `s`
is. -/
theorem columnSpan_le_iff {X : Matrix m ι 𝕜} {s : Finset ι}
    {K : Submodule 𝕜 (EuclideanSpace 𝕜 m)} :
    X.columnSpan s ≤ K ↔ ∀ j ∈ s, X.designCol j ∈ K := by
  rw [columnSpan_def, Submodule.span_le, Set.image_subset_iff]
  simp [Set.subset_def]

theorem columnSpan_mono (X : Matrix m ι 𝕜) {s t : Finset ι} (h : s ⊆ t) :
    X.columnSpan s ≤ X.columnSpan t := by
  rw [columnSpan_def, columnSpan_def]
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h))

/-- The column span has dimension at most the number of columns. -/
theorem finrank_columnSpan_le [StrongRankCondition 𝕜] (X : Matrix m ι 𝕜) (s : Finset ι) :
    Module.finrank 𝕜 (X.columnSpan s) ≤ s.card := by
  classical
  rw [columnSpan_def, ← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

end Span

variable {𝕜 m ι : Type*} [RCLike 𝕜]

/-- A vector lies in the span of the columns indexed by `s` exactly when it is the image `Xβ` of
a vector `β` vanishing outside `s`. -/
theorem mem_columnSpan_iff [Fintype ι] [DecidableEq ι] {X : Matrix m ι 𝕜} {s : Finset ι}
    {v : EuclideanSpace 𝕜 m} :
    v ∈ X.columnSpan s ↔
      ∃ β : EuclideanSpace 𝕜 ι, (∀ j ∉ s, β j = 0) ∧ toEuclideanLin X β = v := by
  have h : X.designCol = toEuclideanLin X ∘ PiLp.basisFun 2 𝕜 ι := by
    ext1 j
    simp [PiLp.basisFun_apply, ← toEuclideanLin_apply_single]
  rw [columnSpan_def, h, Set.image_comp, ← Submodule.map_span, Submodule.mem_map]
  simp only [Module.Basis.mem_span_image_iff_repr_eq_zero, PiLp.basisFun_repr, Finset.mem_coe]

/-- The image `Xβ` lies in the span of the columns indexed by any set containing the support of
`β`. -/
theorem toEuclideanLin_mem_columnSpan [Fintype ι] [DecidableEq ι] (X : Matrix m ι 𝕜)
    (β : EuclideanSpace 𝕜 ι) {s : Finset ι} (hs : ∀ j ∉ s, β j = 0) :
    toEuclideanLin X β ∈ X.columnSpan s :=
  mem_columnSpan_iff.2 ⟨β, hs, rfl⟩

/-! ### The design restricted to a set of columns -/

/-- The range of the restriction of `X` to the columns in `s` is the column span of `s`. -/
theorem range_toEuclideanLin_submatrix [DecidableEq ι] (X : Matrix m ι 𝕜) (s : Finset ι) :
    LinearMap.range (toEuclideanLin (X.submatrix id (Subtype.val : s → ι))) = X.columnSpan s := by
  have h (k : s) : toEuclideanLin (X.submatrix id (Subtype.val : s → ι)) (PiLp.basisFun 2 𝕜 s k) =
      X.designCol k := by
    rw [PiLp.basisFun_apply, toEuclideanLin_apply_single]
    ext i
    simp
  rw [LinearMap.range_eq_map, ← (PiLp.basisFun 2 𝕜 s).span_eq, Submodule.map_span, ← Set.range_comp,
    columnSpan_def, Set.image_eq_range]
  exact congrArg (fun g : s → EuclideanSpace 𝕜 m ↦ Submodule.span 𝕜 (Set.range g)) (funext h)

variable [Fintype m] [DecidableEq ι]

open scoped ComplexOrder in
/-- If the restriction of `X` to the columns in `s` is injective, then the Gram matrix of these
columns, a principal submatrix of `XᴴX`, is invertible. -/
theorem isUnit_det_submatrix_conjTranspose_mul_self {X : Matrix m ι 𝕜} {s : Finset ι}
    (h : Function.Injective (X.submatrix id (Subtype.val : s → ι)).mulVec) :
    IsUnit ((Xᴴ * X).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  rw [submatrix_mul _ _ _ _ _ Function.bijective_id, ← conjTranspose_submatrix,
    ← isUnit_iff_isUnit_det]
  exact (PosDef.conjTranspose_mul_self _ h).isUnit

/-- **The projection onto a column span.** If the Gram matrix `G` of the columns of `X` in `s`, a
principal submatrix of `XᴴX`, is invertible, then the orthogonal projection of `v` onto the span
of these columns is `X_s G⁻¹ X_sᴴ v`. -/
theorem starProjection_columnSpan_apply {X : Matrix m ι 𝕜} {s : Finset ι}
    (hG : IsUnit ((Xᴴ * X).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det)
    (v : EuclideanSpace 𝕜 m) :
    (X.columnSpan s).starProjection v =
      toEuclideanLin (X.submatrix id (Subtype.val : s → ι)) (WithLp.toLp 2
        (((Xᴴ * X).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))⁻¹ *ᵥ
          fun k : s ↦ (Xᴴ *ᵥ v.ofLp) k)) := by
  classical
  set XS := X.submatrix id (Subtype.val : s → ι) with hXS
  set G := (Xᴴ * X).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) with hG_def
  have hGXS : XSᴴ * XS = G := by
    rw [hXS, hG_def, conjTranspose_submatrix, submatrix_mul _ _ _ _ _ Function.bijective_id]
  -- `X_sᴴ v` is the restriction of `Xᴴ v` to the coordinates in `s`
  have hv : XSᴴ *ᵥ v.ofLp = fun k : s ↦ (Xᴴ *ᵥ v.ofLp) k := by
    rw [hXS, conjTranspose_submatrix]
    exact submatrix_id_mulVec Xᴴ Subtype.val v.ofLp
  rw [← range_toEuclideanLin_submatrix, starProjection_range_toEuclideanLin_apply XS (hGXS ▸ hG),
    hGXS, hv]

end Matrix
