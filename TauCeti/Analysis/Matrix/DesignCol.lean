/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Basis.Basic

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
* `Matrix.inner_designCol_toEuclideanLin`: `⟪X_l, X z⟫ = ∑ⱼ z_j ⟪X_l, X_j⟫`.
* `Matrix.inner_designCol_toEuclideanLin_eq_add`: for a unit column `X_l`,
  `⟪X_l, X z⟫ = z_l + ∑_{j ≠ l} z_j ⟪X_l, X_j⟫`.
* `Matrix.toEuclideanLin_apply_single`: `X eⱼ = X_j`.
* `Matrix.toEuclideanLin_eq_zero_of_inner_designCol`: a linear combination of columns that is
  orthogonal to those columns vanishes.
* `Matrix.mem_columnSpan_iff`: the column span of `s` consists of the images `Xβ` of the vectors
  `β` vanishing outside `s`.
* `Matrix.columnSpan_le_iff`: the universal property of the column span.
* `Matrix.finrank_columnSpan_le`: `dim (columnSpan X s) ≤ |s|`.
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

/-- The inner product of the `l`-th column of `A` with `A z` expands along the columns:
`⟪a_l, A z⟫ = ∑ⱼ z_j ⟪a_l, a_j⟫`. -/
theorem inner_designCol_toEuclideanLin (A : Matrix m ι ℝ) (l : ι) (z : EuclideanSpace ℝ ι) :
    ⟪A.designCol l, toEuclideanLin A z⟫ = ∑ j, z j * ⟪A.designCol l, A.designCol j⟫ := by
  classical
  rw [inner_toEuclideanLin_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← inner_designCol, real_inner_comm, mul_comm]

/-- For a unit column `a_i`, `⟪a_i, A v⟫ = v_i + ∑_{j ≠ i} v_j ⟪a_i, a_j⟫`. -/
theorem inner_designCol_toEuclideanLin_eq_add {A : Matrix m ι ℝ} {i : ι}
    (hi : ‖A.designCol i‖ = 1) (v : EuclideanSpace ℝ ι) :
    ⟪A.designCol i, toEuclideanLin A v⟫ =
      v i + ∑ j ∈ Finset.univ.erase i, v j * ⟪A.designCol i, A.designCol j⟫ := by
  rw [inner_designCol_toEuclideanLin, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    real_inner_self_eq_norm_sq, hi, one_pow, mul_one]

omit [Fintype m] in
/-- The image of the `j`-th standard basis vector under `X` is the `j`-th column of `X`. -/
@[simp]
theorem toEuclideanLin_apply_single [RCLike 𝕜] (X : Matrix m ι 𝕜) (j : ι) :
    toEuclideanLin X (EuclideanSpace.single j 1) = X.designCol j := by
  ext i
  simp [mulVec_single]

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

end Matrix
