/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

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

/-- The inner product of the `j`-th column of `X` with `ε` is the `j`-th coordinate of `Xᵀε`. -/
theorem inner_designCol [DecidableEq m] (X : Matrix m ι ℝ) (j : ι) (ε : EuclideanSpace ℝ m) :
    ⟪X.designCol j, ε⟫ = toEuclideanLin Xᵀ ε j := by
  simp [PiLp.inner_apply, mulVec, dotProduct, mul_comm]

end Matrix

namespace Matrix

variable {𝕜 m ι : Type*} [RCLike 𝕜]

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
    X.designCol j ∈ X.columnSpan s :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- The column span of `s` is contained in a submodule exactly when every column indexed by `s`
is. -/
theorem columnSpan_le_iff {X : Matrix m ι 𝕜} {s : Finset ι}
    {K : Submodule 𝕜 (EuclideanSpace 𝕜 m)} :
    X.columnSpan s ≤ K ↔ ∀ j ∈ s, X.designCol j ∈ K := by
  rw [columnSpan_def, Submodule.span_le, Set.image_subset_iff]
  rfl

theorem columnSpan_mono (X : Matrix m ι 𝕜) {s t : Finset ι} (h : s ⊆ t) :
    X.columnSpan s ≤ X.columnSpan t :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h))

/-- The column span has dimension at most the number of columns. -/
theorem finrank_columnSpan_le (X : Matrix m ι 𝕜) (s : Finset ι) :
    Module.finrank 𝕜 (X.columnSpan s) ≤ s.card := by
  classical
  rw [columnSpan_def, ← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- A vector lies in the span of the columns indexed by `s` exactly when it is the image `Xβ` of
a vector `β` vanishing outside `s`. -/
theorem mem_columnSpan_iff [Fintype ι] [DecidableEq ι] {X : Matrix m ι 𝕜} {s : Finset ι}
    {v : EuclideanSpace 𝕜 m} :
    v ∈ X.columnSpan s ↔
      ∃ β : EuclideanSpace 𝕜 ι, (∀ j ∉ s, β j = 0) ∧ toEuclideanLin X β = v := by
  have hsum (β : EuclideanSpace 𝕜 ι) :
      toEuclideanLin X β = ∑ j ∈ s, β j • X.designCol j + ∑ j ∈ sᶜ, β j • X.designCol j := by
    rw [Finset.sum_add_sum_compl]
    ext i
    simp [mulVec, dotProduct, mul_comm]
  rw [columnSpan_def, Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 fun j ↦ if j ∈ s then c j else 0, fun j hj ↦ by simp [hj], ?_⟩
    rw [hsum]
    simp +contextual
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, ?_⟩
    rw [hsum, Finset.sum_eq_zero (s := sᶜ) fun j hj ↦ by
      rw [hβ j (Finset.mem_compl.1 hj), zero_smul], add_zero]

/-- The image `Xβ` lies in the span of the columns indexed by any set containing the support of
`β`. -/
theorem toEuclideanLin_mem_columnSpan [Fintype ι] [DecidableEq ι] (X : Matrix m ι 𝕜)
    (β : EuclideanSpace 𝕜 ι) {s : Finset ι} (hs : ∀ j ∉ s, β j = 0) :
    toEuclideanLin X β ∈ X.columnSpan s :=
  mem_columnSpan_iff.2 ⟨β, hs, rfl⟩

end Matrix
