/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Gram.RCLike
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Hermitian Gram map

Let `𝕜` be `ℝ` or `ℂ`. For a Hermitian matrix `J` over `𝕜` the Gram matrix `Xᴴ J X` of the columns
of a matrix `X` is Hermitian, so `X ↦ Xᴴ J X` is a map `Matrix.IsHermitian.gram` into the real
submodule `selfAdjoint.submodule ℝ (Matrix m m 𝕜)` of Hermitian matrices. It is continuous and
measurable, and it is invariant under left multiplication by matrices `g` with `star g * J * g = J`.
The case `J = 1` is `Matrix.hermitianGram`, `Y ↦ Yᴴ Y`, invariant under unitary matrices.

The Gram matrix `X Xᴴ` of the rows of `X` is `Matrix.rowGram X`. Left multiplication of `X` by a
square matrix acts on it by a congruence, and every positive semidefinite matrix is the row Gram
matrix of its square root.

## Main declarations

* `Matrix.IsHermitian.gram hJ X`: the Gram matrix `Xᴴ J X`, as a Hermitian matrix.
* `Matrix.IsHermitian.preimage_gram`: the preimage of a set `S` under the Gram map is the set of
  matrices `X` with `Xᴴ J X ∈ S`.
* `Matrix.IsHermitian.gram_mul`: `hJ.gram (g * X) = hJ.gram X` if `star g * J * g = J`.
* `Matrix.hermitianGram Y`: the Gram matrix `Yᴴ Y`, as a Hermitian matrix.
* `Matrix.IsHermitian.gram_one`: the Gram map of the form `1` is `Matrix.hermitianGram`.
* `Matrix.hermitianGram_unitary_mul`: `hermitianGram (u * Y) = hermitianGram Y` for `u` unitary.
* `Matrix.rowGram X`: the Gram matrix `X Xᴴ` of the rows of `X`, as a Hermitian matrix.
* `Matrix.rowGram_mul_unitary`: `rowGram (X * u) = rowGram X` for `u` unitary.
* `Matrix.rowGram_mul`: `rowGram (C * X) = C * rowGram X * Cᴴ`.
* `Matrix.posDef_rowGram`: `rowGram X` is positive definite when the rows of `X` are linearly
  independent.
* `Matrix.PosSemidef.rowGram_sqrt`: `rowGram (CFC.sqrt A) = A` for positive semidefinite `A`.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {l m : Type*} [Fintype l]

/-- The Gram matrix `Xᴴ J X` of the columns of `X` for the Hermitian form `J`, as a point of the
Hermitian subspace. -/
def IsHermitian.gram {J : Matrix l l 𝕜} (hJ : J.IsHermitian) (X : Matrix l m 𝕜) :
    selfAdjoint.submodule ℝ (Matrix m m 𝕜) :=
  ⟨Xᴴ * J * X, isHermitian_conjTranspose_mul_mul X hJ⟩

namespace IsHermitian

variable {J : Matrix l l 𝕜} (hJ : J.IsHermitian)
include hJ

/-- The underlying matrix of `hJ.gram X` is `Xᴴ * J * X`. -/
@[simp] theorem coe_gram (X : Matrix l m 𝕜) : (hJ.gram X : Matrix m m 𝕜) = Xᴴ * J * X := (rfl)

/-- The preimage of a set `S` of Hermitian matrices under the Gram map is the set of matrices `X`
with `Xᴴ J X ∈ S`. -/
theorem preimage_gram (S : Set (selfAdjoint.submodule ℝ (Matrix m m 𝕜))) :
    (hJ.gram : Matrix l m 𝕜 → _) ⁻¹' S = (fun X ↦ Xᴴ * J * X) ⁻¹' ((↑) '' S) := by
  conv_lhs => rw [← Set.preimage_image_eq S Subtype.coe_injective, ← Set.preimage_comp]
  simp only [Function.comp_def, hJ.coe_gram]

/-- The Gram map is invariant under left multiplication by a matrix `g` preserving the form,
`star g * J * g = J`. -/
theorem gram_mul {g : Matrix l l 𝕜} (hg : star g * J * g = J) (X : Matrix l m 𝕜) :
    hJ.gram (g * X) = hJ.gram X :=
  Subtype.ext <| by
    simpa only [coe_gram] using conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := 𝕜) hg X X

/-- The Gram map is continuous. -/
@[fun_prop] theorem continuous_gram : Continuous (hJ.gram : Matrix l m 𝕜 → _) :=
  (Continuous.matrix_mul (Continuous.matrix_mul (by fun_prop) continuous_const)
    continuous_id).subtype_mk _

/-- The Gram map is measurable: each entry of `Xᴴ J X` is a finite sum of products of entries of
`X` and constants. -/
@[fun_prop] theorem measurable_gram [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (hJ.gram : Matrix l m 𝕜 → _) := by
  refine Measurable.subtype_mk (.of_eval fun a ↦ .of_eval fun b ↦ ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum _ fun i _ ↦ by fun_prop

end IsHermitian

/-- The Gram matrix `Yᴴ Y` of the columns of a matrix `Y`, as a Hermitian matrix. -/
def hermitianGram (Y : Matrix l m 𝕜) : selfAdjoint.submodule ℝ (Matrix m m 𝕜) :=
  ⟨Yᴴ * Y, isHermitian_conjTranspose_mul_self Y⟩

/-- The underlying matrix of `hermitianGram Y` is `Yᴴ * Y`. -/
@[simp] theorem coe_hermitianGram (Y : Matrix l m 𝕜) :
    (hermitianGram Y : Matrix m m 𝕜) = Yᴴ * Y := (rfl)

/-- The Gram map of the form `1` is `hermitianGram`. -/
@[simp] theorem IsHermitian.gram_one [DecidableEq l] (h : (1 : Matrix l l 𝕜).IsHermitian) :
    (h.gram : Matrix l m 𝕜 → _) = hermitianGram :=
  funext fun Y ↦ Subtype.ext <| by rw [coe_gram, Matrix.mul_one, coe_hermitianGram]

/-- The Gram map is invariant under left multiplication by a unitary matrix. -/
theorem hermitianGram_unitary_mul [DecidableEq l] {u : Matrix l l 𝕜} (hu : u ∈ unitaryGroup l 𝕜)
    (Y : Matrix l m 𝕜) : hermitianGram (u * Y) = hermitianGram Y := by
  rw [← isHermitian_one.gram_one,
    isHermitian_one.gram_mul (by rw [Matrix.mul_one, mem_unitaryGroup_iff'.1 hu])]

/-- The Gram map is continuous. -/
@[fun_prop] theorem continuous_hermitianGram :
    Continuous (hermitianGram : Matrix l m 𝕜 → _) := by
  classical exact (isHermitian_one (n := l) (α := 𝕜)).gram_one ▸ isHermitian_one.continuous_gram

/-- The Gram map is measurable. -/
@[fun_prop] theorem measurable_hermitianGram [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (hermitianGram : Matrix l m 𝕜 → _) := by
  classical exact (isHermitian_one (n := l) (α := 𝕜)).gram_one ▸ isHermitian_one.measurable_gram

/-- The Gram matrix `X Xᴴ` of the rows of a matrix `X`, as a Hermitian matrix: the Gram matrix
`Matrix.hermitianGram Xᴴ` of the columns of `Xᴴ`. -/
def rowGram (X : Matrix m l 𝕜) : selfAdjoint.submodule ℝ (Matrix m m 𝕜) :=
  hermitianGram Xᴴ

/-- The defining formula of `rowGram`. As a `simp` lemma it rewrites `hermitianGram Xᴴ`. -/
@[simp ←] theorem rowGram_def (X : Matrix m l 𝕜) : rowGram X = hermitianGram Xᴴ := (rfl)

/-- The row Gram matrix of `Xᴴ` is the column Gram matrix of `X`. -/
@[simp] theorem rowGram_conjTranspose (X : Matrix l m 𝕜) : rowGram Xᴴ = hermitianGram X := by
  rw [rowGram_def, conjTranspose_conjTranspose]

/-- The underlying matrix of `rowGram X` is `X * Xᴴ`. -/
@[simp] theorem coe_rowGram (X : Matrix m l 𝕜) : (rowGram X : Matrix m m 𝕜) = X * Xᴴ := by
  rw [rowGram_def, coe_hermitianGram, conjTranspose_conjTranspose]

/-- The Gram map of the rows is invariant under right multiplication by a unitary matrix. -/
theorem rowGram_mul_unitary [DecidableEq l] {u : Matrix l l 𝕜} (hu : u ∈ unitaryGroup l 𝕜)
    (X : Matrix m l 𝕜) : rowGram (X * u) = rowGram X := by
  rw [rowGram_def, conjTranspose_mul, ← star_eq_conjTranspose u,
    hermitianGram_unitary_mul (Unitary.star_mem hu), ← rowGram_def]

/-- The Gram map of the rows is continuous. -/
@[fun_prop] theorem continuous_rowGram : Continuous (rowGram : Matrix m l 𝕜 → _) :=
  continuous_hermitianGram.comp (by fun_prop)

/-- The Gram map of the rows is measurable. -/
@[fun_prop] theorem measurable_rowGram [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (rowGram : Matrix m l 𝕜 → _) :=
  measurable_hermitianGram.comp <| .of_eval fun i ↦ .of_eval fun j ↦
    continuous_star.measurable.comp (by fun_prop : Measurable fun X : Matrix m l 𝕜 ↦ X j i)

variable [Fintype m]

/-- Left multiplication by `C` acts on the row Gram matrix by the congruence `A ↦ C * A * Cᴴ`. -/
theorem rowGram_mul (C : Matrix m m 𝕜) (X : Matrix m l 𝕜) :
    rowGram (C * X) = selfAdjointConjugate ℝ C (rowGram X) :=
  Subtype.ext <| by
    simp only [coe_rowGram, coe_selfAdjointConjugate_apply, conjTranspose_mul, Matrix.mul_assoc]

open scoped ComplexOrder in
/-- The row Gram matrix of a matrix whose rank is its number of rows is positive definite. -/
theorem posDef_rowGram {X : Matrix m l 𝕜} (hX : X.rank = Fintype.card m) :
    (rowGram X : Matrix m m 𝕜).PosDef := by
  rw [coe_rowGram]
  exact PosDef.mul_conjTranspose_self X ((rank_eq_card_iff_vecMul_injective X).1 hX)

/-- The determinant of the row Gram matrix of a square matrix `X` is `‖det X‖ ^ 2`. -/
theorem re_det_coe_rowGram [DecidableEq l] (X : Matrix l l 𝕜) :
    RCLike.re (rowGram X : Matrix l l 𝕜).det = ‖X.det‖ ^ 2 := by
  rw [coe_rowGram, det_mul_comm, det_conjTranspose_mul_self, RCLike.ofReal_re]

open scoped Classical ComplexOrder MatrixOrder in
/-- A positive semidefinite matrix is the row Gram matrix of its square root. -/
theorem PosSemidef.rowGram_sqrt {A : selfAdjoint.submodule ℝ (Matrix l l 𝕜)}
    (hA : (A : Matrix l l 𝕜).PosSemidef) : rowGram (CFC.sqrt (A : Matrix l l 𝕜)) = A :=
  Subtype.ext <| by
    rw [coe_rowGram, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ hA.nonneg]

end Matrix
